import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Set Filter Metric MeasureTheory Topology Module
open scoped ENNReal
noncomputable section
namespace Elastic.Balls
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]

/-- An uncentred weak estimate. Applying Vitali directly to the
witnessing balls avoids a centred maximal function. -/
theorem cover_estimate (ν : Measure E) (s : Set E) (R : ℝ) (A : ℝ≥0∞)
    (witness : ∀ᵐ x ∂μ, x ∈ s → ∃ z : E, ∃ r : ℝ, 0 < r ∧ r ≤ R ∧
      x ∈ ball z r ∧ μ (ball z r) ≤ A * ν (ball z r)) :
    μ s ≤ ENNReal.ofReal ((4:ℝ) ^ finrank ℝ E) * (A * ν univ) := by
  let T : Set (E × ℝ) := {p | 0 < p.2 ∧ p.2 ≤ R ∧
    μ (ball p.1 p.2) ≤ A * ν (ball p.1 p.2)}
  obtain ⟨u,hu,hd,hcover⟩ :=
    Vitali.exists_disjoint_subfamily_covering_enlargement_ball T Prod.fst Prod.snd R
      (fun _ h => h.2.1) 4 (by norm_num)
  have hu' := hd.countable_of_isOpen (fun _ _ => isOpen_ball)
    (fun i hi => ⟨i.1,mem_ball_self (hu hi).1⟩)
  let _ : Countable u := hu'.to_subtype
  let U (i : u) := ball i.val.1 i.val.2
  let V (i : u) := ball i.val.1 (4 * i.val.2)
  have sub : s ≤ᵐ[μ] ⋃ i, V i := by
    filter_upwards [witness] with x hx hxs
    obtain ⟨z,r,hr,hr',hx',he⟩ := hx hxs
    obtain ⟨i,hi,hsub⟩ := hcover (z,r) ⟨hr,hr',he⟩
    exact mem_iUnion.mpr ⟨⟨i,hi⟩, hsub hx'⟩
  have hpair : Pairwise (Function.onFun Disjoint U) := by
    intro i j hij
    exact hd i.property j.property (fun he => hij (Subtype.ext he))
  have size (i : u) : μ (V i) ≤
      ENNReal.ofReal ((4:ℝ) ^ finrank ℝ E) * (A * ν (U i)) := by
    unfold V
    rw [Measure.addHaar_ball_mul_of_pos μ _ (by norm_num : (0:ℝ)<4)]
    gcongr
    have h := (hu i.property).2.2
    rw [Measure.addHaar_ball μ _ (hu i.property).1.le] at h
    rw [Measure.addHaar_ball μ _ (hu i.property).1.le]
    exact h
  calc
    _ ≤ μ (⋃ i, V i) := measure_mono_ae sub
    _ ≤ ∑' i, μ (V i) := measure_iUnion_le V
    _ ≤ ∑' i, ENNReal.ofReal ((4:ℝ) ^ finrank ℝ E) * (A * ν (U i)) :=
      tsum_le_tsum size
    _ ≤ _ := by
      rw [ENNReal.tsum_mul_left, ENNReal.tsum_mul_left,
        ← measure_iUnion hpair (fun _ => measurableSet_ball)]
      gcongr
      exact subset_univ _


def ctr (a x : E) (t : ℝ) := a + (1-t) • (x-a)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem geom {a x : E} {R t : ℝ} (hx : x ∈ ball a R) (ht : 0 < t) (h1 : t ≤ 1) :
    x ∈ ball (ctr a x t) (t*R) ∧ ball (ctr a x t) (t*R) ⊆ ball a R := by
  rw [mem_ball,dist_eq_norm] at hx
  constructor
  · rw [mem_ball,dist_eq_norm,ctr,sub_add_eq_sub_sub,sub_smul,one_smul,
      sub_sub_cancel,norm_smul,Real.norm_eq_abs,abs_of_pos ht]
    exact mul_lt_mul_of_pos_left hx ht
  · intro y hy
    have hd : dist (ctr a x t) a ≤ (1-t)*R := by
      rw [dist_eq_norm,ctr,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
        abs_of_nonneg (sub_nonneg.mpr h1)]
      exact mul_le_mul_of_nonneg_left hx.le (sub_nonneg.mpr h1)
    exact mem_ball.mpr ((dist_triangle y (ctr a x t) a).trans_lt
      (by linarith [mem_ball.mp hy]))

theorem avgContinuous (μ : Measure E) [Measure.IsAddHaarMeasure μ] {f : E → ℝ}
    (hi : Integrable f μ) (a x : E) {R : ℝ} (hR : 0 < R) :
    ContinuousOn (fun t => ⨍ y in ball (ctr a x t) (t*R), f y ∂μ) (Ioi 0) := by
  intro t ht
  have ht' : 0 < t := ht
  have ct : Continuous (ctr a x) := by unfold ctr; fun_prop
  have ch : ContinuousAt (fun s => ∫ y in ball (ctr a x s) (s*R), f y ∂μ) t := by
    simp_rw [← integral_indicator measurableSet_ball]
    apply continuousAt_of_dominated _ _ hi.norm
    · filter_upwards [measure_eq_zero_iff_ae_notMem.mp
        (Measure.addHaar_sphere μ (ctr a x t) (t*R))] with y hy
      have hd : Continuous (fun s => dist y (ctr a x s)) := continuous_const.dist ct
      have hr : Continuous (fun s => s*R) := continuous_id.mul continuous_const
      have ne : dist y (ctr a x t) ≠ t*R := hy
      rcases ne.lt_or_gt with h|h
      · apply ContinuousAt.congr (continuousAt_const (y := f y))
        filter_upwards [hd.continuousAt.eventually_lt hr.continuousAt h] with s hs
        exact (indicator_of_mem (mem_ball.mpr hs) f).symm
      · apply ContinuousAt.congr (continuousAt_const (y := (0:ℝ)))
        filter_upwards [hr.continuousAt.eventually_lt hd.continuousAt h] with s hs
        exact (indicator_of_notMem (fun hm => hs.not_ge (mem_ball.mp hm).le) f).symm
    · exact Eventually.of_forall fun _ => hi.aestronglyMeasurable.indicator measurableSet_ball
    · exact Eventually.of_forall fun _ => Eventually.of_forall fun _ => norm_indicator_le_norm_self _ _
  have cm : ContinuousAt (fun s => μ.real (ball (ctr a x s) (s*R))) t := by
    have c : Continuous (fun s : ℝ => (s*R)^finrank ℝ E * μ.real (ball (0:E) 1)) := by fun_prop
    apply c.continuousAt.congr
    filter_upwards [lt_mem_nhds ht'] with s hs
    have hs' : 0 < s*R := mul_pos hs hR
    rw [measureReal_def,measureReal_def,Measure.addHaar_ball μ _ hs'.le,
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity)]
  have hp : μ.real (ball (ctr a x t) (t*R)) ≠ 0 :=
    (ENNReal.toReal_pos (measure_ball_pos _ _ (by positivity)).ne' measure_ball_lt_top.ne).ne'
  simp_rw [setAverage_eq,smul_eq_mul]
  exact ((cm.inv₀ hp).mul ch).continuousWithinAt


theorem diff (μ : Measure E) [Measure.IsAddHaarMeasure μ] {f : E → ℝ}
    (hi : Integrable f μ) (a : E) {R : ℝ} (hR : 0 < R) :
    ∀ᵐ x ∂μ, x ∈ ball a R →
      Tendsto (fun t => ⨍ y in ball (ctr a x t) (t*R), f y ∂μ) (𝓝[>] 0) (𝓝 (f x)) := by
  filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average μ hi.locallyIntegrable 1] with x hx h
  have tlim : Tendsto (fun t => t*R) (𝓝[>] (0:ℝ)) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,?_⟩
    · simpa using ((continuousAt_id (x := (0:ℝ))).continuousWithinAt
        (s := Ioi 0) |>.tendsto.mul_const R)
    · filter_upwards [self_mem_nhdsWithin] with t ht
      exact mul_pos (show 0 < t from ht) hR
  have member : ∀ᶠ t in 𝓝[>] (0:ℝ), x ∈ closedBall (ctr a x t) (1*(t*R)) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by norm_num : (0:ℝ)<1))] with t ht ht'
    rw [one_mul]
    exact ball_subset_closedBall (geom h ht (le_of_lt ht')).1
  refine (hx (ctr a x) (fun t => t*R) tlim member).congr fun t => ?_
  have eq : closedBall (ctr a x t) (t*R) =ᵐ[μ] ball (ctr a x t) (t*R) := by
    filter_upwards [measure_eq_zero_iff_ae_notMem.mp
      (Measure.addHaar_sphere μ (ctr a x t) (t*R))] with y hy
    exact (show dist y (ctr a x t) ≤ t*R ↔ dist y (ctr a x t) < t*R from
      ⟨fun hl => lt_of_le_of_ne hl hy,le_of_lt⟩)
  rw [setAverage_eq,setAverage_eq,setIntegral_congr_set eq,
      measureReal_def,measureReal_def,measure_congr eq]


/-- One-sided limit at a selected point, followed by the intermediate value theorem. -/
theorem cross {g : ℝ → ℝ} {a b : ℝ} (hg : ContinuousOn g (Ioi 0))
    (hl : Tendsto g (𝓝[>] 0) (𝓝 b))
    (h : (b < a ∧ a ≤ g 1) ∨ (g 1 ≤ a ∧ a < b)) :
    ∃ t : ℝ, 0 < t ∧ t ≤ 1 ∧ g t = a := by
  have h1 : ∀ᶠ t in 𝓝[>] (0:ℝ), t < 1 :=
    mem_nhdsWithin_of_mem_nhds (gt_mem_nhds zero_lt_one)
  rcases h with h | h
  · obtain ⟨u,⟨hu,hu'⟩,hgu⟩ :=
      (((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and h1).and (hl.eventually (gt_mem_nhds h.1))).exists
    have hu0 : 0 < u := hu
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc hu'.le
      (hg.mono (fun _ hy => hu0.trans_le hy.1)) (show a ∈ Icc (g u) (g 1) from ⟨le_of_lt hgu,h.2⟩)
    exact ⟨t,hu0.trans_le ht.1,ht.2,he⟩
  · obtain ⟨u,⟨hu,hu'⟩,hgu⟩ :=
      (((show ∀ᶠ t in 𝓝[>] (0:ℝ), 0 < t from self_mem_nhdsWithin).and h1).and (hl.eventually (lt_mem_nhds h.2))).exists
    have hu0 : 0 < u := hu
    obtain ⟨t,ht,he⟩ := intermediate_value_Icc' hu'.le
      (hg.mono (fun _ hy => hu0.trans_le hy.1)) (show a ∈ Icc (g 1) (g u) from ⟨h.1,le_of_lt hgu⟩)
    exact ⟨t,hu0.trans_le ht.1,ht.2,he⟩


/-- Ball-by-ball selection. The only cost input here is a bound on balls
whose fraction is exactly α. No continuity of the labels is assumed. -/
theorem minority (ν : Measure E) (a : E) {R α : ℝ} (hR : 0 < R)
    (hp : 0 < α) (hl : α < 1) {f : E → ℝ} (hi : Integrable f μ)
    {A : ℝ≥0∞}
    (cost : ∀ z : E, ∀ r : ℝ, 0 < r → ball z r ⊆ ball a R →
      (⨍ y in ball z r, f y ∂μ) = α → μ (ball z r) ≤ A * ν (ball z r)) :
    min (μ {x ∈ ball a R | f x = 0}) (μ {x ∈ ball a R | f x = 1}) ≤
      ENNReal.ofReal ((4:ℝ) ^ finrank ℝ E) * (A * ν univ) := by
  let m := ⨍ y in ball a R, f y ∂μ
  let b : ℝ := if α ≤ m then 0 else 1
  have aux : min (μ {x ∈ ball a R | f x = 0}) (μ {x ∈ ball a R | f x = 1}) ≤
      μ {x ∈ ball a R | f x = b} := by
    unfold b
    split
    · exact min_le_left _ _
    · exact min_le_right _ _
  apply aux.trans
  apply cover_estimate ν _ R
  filter_upwards [diff μ hi a hR] with x h hx
  let g := fun t => ⨍ y in ball (ctr a x t) (t*R), f y ∂μ
  have e : g 1 = m := by simp [g,m,ctr]
  have alt : (f x < α ∧ α ≤ g 1) ∨ (g 1 ≤ α ∧ α < f x) := by
    rw [hx.2,e]
    unfold b
    split
    · exact .inl ⟨hp,by assumption⟩
    · exact .inr ⟨by linarith,hl⟩
  obtain ⟨t,ht,ht1,htg⟩ := cross (avgContinuous μ hi a x hR) (h hx.1) alt
  obtain ⟨mem,sub⟩ := geom hx.1 ht ht1
  exact ⟨ctr a x t,t*R,mul_pos ht hR,mul_le_of_le_one_left hR.le ht1,
    mem,cost _ _ (mul_pos ht hR) sub htg⟩


/-- Proposition 5 for any integrable label f (extended off the ball) and
integrable distance d. Only the small-fraction implication is imported.
The result is stated in terms of real measures and a positive-part integral. -/
theorem tail (μ : Measure E) [Measure.IsAddHaarMeasure μ] {c ε : ℝ}
    (hc : 0 < c) (he : 0 < ε) :
    ∃ T C : ℝ, 0 < T ∧ 0 < C ∧ ∀ (a : E) (R : ℝ) (f d : E → ℝ),
      0 < R → Integrable f μ → IntegrableOn d (ball a R) μ →
      (∀ z : E, ∀ r : ℝ, 0 < r → ball z r ⊆ ball a R →
        (⨍ y in ball z r, f y ∂μ) ≤ ε →
        c * (⨍ y in ball z r, f y ∂μ) ≤ (⨍ y in ball z r, d y ∂μ)) →
      min (μ.real {x ∈ ball a R | f x = 0}) (μ.real {x ∈ ball a R | f x = 1}) ≤
        C * (∫ x in ball a R, max (d x - T) 0 ∂μ) := by
  let α := min ε 1 / 2
  have hp : 0 < α := by unfold α; positivity
  have ha : α ≤ ε := by unfold α; linarith [min_le_left ε 1]
  have hl : α < 1 := by unfold α; linarith [min_le_right ε 1]
  let T := c*α/2
  have ht : 0 < T := by unfold T; positivity
  let D := (4:ℝ)^finrank ℝ E
  have hd : 0 < D := by unfold D; positivity
  refine ⟨T,D*T⁻¹,ht,by positivity,?_⟩
  intro a R f d hR hi hid hcost
  let g := fun x => max (d x-T) 0
  let U := ball a R
  have hu : μ U < ∞ := measure_ball_lt_top
  have gi : IntegrableOn g U μ :=
    (hid.sub (integrableOn_const hu.ne)).sup (integrableOn_const hu.ne)
  let ν := (μ.restrict U).withDensity (fun x => ENNReal.ofReal (g x))
  have nu : ν univ = ENNReal.ofReal (∫ x in U, g x ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal gi
      (Eventually.of_forall (fun _ => le_max_right _ _))]
    simp [ν,withDensity_apply]
  have hcost' (z : E) (r : ℝ) (hr : 0 < r) (sub : ball z r ⊆ U)
      (heq : (⨍ y in ball z r, f y ∂μ) = α) :
      μ (ball z r) ≤ ENNReal.ofReal T⁻¹ * ν (ball z r) := by
    have h := hcost z r hr sub (heq.le.trans ha)
    have hpos : 0 < μ.real (ball z r) :=
      ENNReal.toReal_pos (measure_ball_pos _ _ hr).ne' measure_ball_lt_top.ne
    rw [heq,setAverage_eq,smul_eq_mul,← div_eq_inv_mul,le_div_iff₀ hpos] at h
    have gd : IntegrableOn g (ball z r) μ := gi.mono_set sub
    have aux : (∫ x in ball z r, d x ∂μ) - μ.real (ball z r)*T ≤
        ∫ x in ball z r, g x ∂μ := by
      rw [← smul_eq_mul,← setIntegral_const,
        ← integral_sub (hid.mono_set sub) (integrableOn_const measure_ball_lt_top.ne)]
      exact integral_mono_ae ((hid.mono_set sub).sub (integrableOn_const measure_ball_lt_top.ne))
        gd (Eventually.of_forall (fun _ => le_max_left _ _))
    have hn : ν (ball z r) = ENNReal.ofReal (∫ x in ball z r, g x ∂μ) := by
      unfold ν
      rw [withDensity_apply _ measurableSet_ball,Measure.restrict_restrict measurableSet_ball,
        inter_eq_left.mpr sub,ofReal_integral_eq_lintegral_ofReal gd
        (Eventually.of_forall (fun _ => le_max_right _ _))]
    have cmp : μ.real (ball z r) ≤ T⁻¹ * (∫ x in ball z r, g x ∂μ) := by
      rw [← div_eq_inv_mul,le_div_iff₀ ht]
      unfold T at *
      linarith only [h,aux]
    rw [hn,← ENNReal.ofReal_mul (by positivity : 0 ≤ T⁻¹)]
    simpa only [measureReal_def,ENNReal.ofReal_toReal measure_ball_lt_top.ne] using
      (ENNReal.ofReal_le_ofReal cmp)
  have m := minority ν a hR hp hl hi hcost'
  rw [nu,← ENNReal.ofReal_mul (by positivity : 0 ≤ T⁻¹),
    ← ENNReal.ofReal_mul hd.le,← mul_assoc] at m
  have fin (v : ℝ) : μ {x ∈ ball a R | f x = v} ≠ ∞ :=
    ((measure_mono (show {x ∈ ball a R | f x = v} ⊆ U from fun _ h => h.1)).trans_lt hu).ne
  have nn : 0 ≤ D * T⁻¹ * (∫ x in U, g x ∂μ) :=
    mul_nonneg (by positivity) (integral_nonneg (fun _ => le_max_right _ _))
  rcases min_le_iff.mp m with h|h
  · exact (min_le_left _ _).trans ((ENNReal.ofReal_le_ofReal_iff nn).mp
      (by rw [measureReal_def,ENNReal.ofReal_toReal (fin 0)]; exact h))
  · exact (min_le_right _ _).trans ((ENNReal.ofReal_le_ofReal_iff nn).mp
      (by rw [measureReal_def,ENNReal.ofReal_toReal (fin 1)]; exact h))

end Elastic.Balls
end
