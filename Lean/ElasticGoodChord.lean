import ElasticGoodDyadic

/-! Poincaré on the clipped balls from a single almost-every-pair line
inequality on the unit ball. The majorant need only be integrable. -/
open MeasureTheory Metric Module Filter Set
open MeasureTheory.Measure
open scoped Topology ENNReal NNReal
noncomputable section
namespace Elastic.Good

private theorem joint_sections {X T : Type*} [MeasurableSpace X] [MeasurableSpace T]
    {ν : Measure X} {σ : Measure T} [IsFiniteMeasure ν] [IsFiniteMeasure σ]
    {w : X × T → ℝ} (hw : Measurable w) (hn : ∀ z, 0 ≤ w z)
    (hi : ∀ t, Integrable (fun x => w (x,t)) ν)
    {C : ℝ} (hb : ∀ t, (∫ x, w (x,t) ∂ν) ≤ C) : Integrable w (ν.prod σ) := by
  refine (integrable_prod_iff' hw.aestronglyMeasurable).mpr
    ⟨Eventually.of_forall hi, ?_⟩
  refine (integrable_const C).mono'
    (hw.stronglyMeasurable.norm.integral_prod_left' (μ := ν)).aestronglyMeasurable ?_
  filter_upwards with t
  have hp : 0 ≤ ∫ x, w (x,t) ∂ν := integral_nonneg fun x => hn _
  simp only [Real.norm_eq_abs, abs_of_nonneg (hn _), abs_of_nonneg hp]
  exact hb t

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

private theorem joint_scale {g : E → ℝ} (hm : Measurable g) (hi : Integrable g μ)
    (hn : ∀ z, 0 ≤ g z) {U : Set E} (hu : μ U ≠ ∞)
    {a : ℝ} (ha : 1/2 ≤ a) (b : ℝ) :
    Integrable (fun z : E × E => g (a • z.1 + b • z.2))
      ((μ.restrict U).prod (μ.restrict U)) := by
  have : IsFiniteMeasure (μ.restrict U) := ⟨by simpa using hu.lt_top⟩
  refine joint_sections (C := 2 ^ finrank ℝ E * ∫ z, g z ∂μ)
    (hm.comp (show Continuous (fun z : E × E => a • z.1 + b • z.2) by fun_prop).measurable)
    (fun _ => hn _) ?_ ?_
  · intro y
    exact ((hi.comp_add_right (b • y)).comp_smul
      (show a ≠ 0 by linarith)).integrableOn
  · intro y
    exact Elastic.Analysis.conditional_chord hi hn ha (b • y) U

theorem joint_chord {g : E → ℝ} (hm : Measurable g) (hi : Integrable g μ)
    (hn : ∀ z, 0 ≤ g z) {U : Set E} (hu : μ U ≠ ∞) (t : ℝ) :
    Integrable (fun z : E × E => g ((1-t) • z.1 + t • z.2))
      ((μ.restrict U).prod (μ.restrict U)) := by
  have : IsFiniteMeasure (μ.restrict U) := ⟨by simpa using hu.lt_top⟩
  rcases le_total (1/2 : ℝ) t with ht | ht
  · have h := (joint_scale hm hi hn hu ht (1-t)).swap
    simpa only [Function.comp_def, Prod.fst_swap, Prod.snd_swap, add_comm (t • _) ((1-t) • _)]
      using h
  · exact joint_scale hm hi hn hu (show 1/2 ≤ 1 - t by linarith) t

/-- The full pair/time pullback is integrable even for an unbounded
nonnegative Borel integrand. This justifies interchange of the integrals. -/
theorem integrable_segments {g : E → ℝ} (hm : Measurable g) (hi : Integrable g μ)
    (hn : ∀ z, 0 ≤ g z) {U : Set E} (hu : μ U ≠ ∞) :
    Integrable (fun p : (E × E) × ℝ => g ((1-p.2) • p.1.1 + p.2 • p.1.2))
      (((μ.restrict U).prod (μ.restrict U)).prod (volume.restrict (Ioc (0 : ℝ) 1))) := by
  have : IsFiniteMeasure (μ.restrict U) := ⟨by simpa using hu.lt_top⟩
  refine joint_sections (C := μ.real U * (2 ^ finrank ℝ E * ∫ z, g z ∂μ))
    (hm.comp (show Continuous (fun p : (E × E) × ℝ =>
      (1-p.2) • p.1.1 + p.2 • p.1.2) by fun_prop).measurable)
    (fun _ => hn _) (joint_chord hm hi hn hu) ?_
  intro t
  exact Elastic.Analysis.chord_density hi hn t hu (joint_chord hm hi hn hu t)

omit [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E]
    [Measure.IsAddHaarMeasure μ] in
theorem oscillation_le_pairs {U : Set E} (hu : μ U ≠ ∞) {f : E → V}
    (hf : IntegrableOn f U μ) :
    μ.real U * (∫ y in U, ‖f y - (⨍ z in U, f z ∂μ)‖ ∂μ) ≤
      ∫ z : E × E, ‖f z.2 - f z.1‖ ∂(μ.restrict U).prod (μ.restrict U) := by
  let ν := μ.restrict U
  have : IsFiniteMeasure ν := ⟨by simpa [ν] using hu.lt_top⟩
  have hi : Integrable f ν := hf
  have hpair : Integrable (fun z : E × E => ‖f z.2 - f z.1‖) (ν.prod ν) :=
    ((hi.comp_snd ν).sub (hi.comp_fst ν)).norm
  rw [← integral_const_mul, integral_prod _ hpair]
  apply integral_mono_of_nonneg _ hpair.integral_prod_left
  · filter_upwards with y
    simpa only [dist_comm _ (f y), dist_eq_norm] using
      mean_comparison (Subset.rfl : U ⊆ U) hu hf (f y)
  · filter_upwards with y
    exact mul_nonneg measureReal_nonneg (norm_nonneg _)

/-- One line inequality on almost every pair in the original ball. -/
def ChordMajorant (μ : Measure E) (f : E → V) (g : E → ℝ) : Prop :=
  ∀ᵐ z : E × E ∂(μ.restrict (ball (0:E) 1)).prod (μ.restrict (ball (0:E) 1)),
    ‖f z.2 - f z.1‖ ≤ dist z.1 z.2 *
      ∫ t in Ioc (0:ℝ) 1, g ((1-t) • z.1 + t • z.2)

theorem poincare_of_lines [Nontrivial E] {f:E→V} {g:E→ℝ}
    (hf : IntegrableOn f (ball 0 1) μ) (hg : Measurable g)
    (hi : IntegrableOn g (ball 0 1) μ) (hn : ∀z,0≤g z) (hline : ChordMajorant μ f g) :
    Poincare μ f g (2 * 2 ^ finrank ℝ E) := by
  intro x hx r hr _
  let U := clip x r
  let B := ball (0:E) 1
  let ν := μ.restrict U
  let P := ν.prod ν
  let T := volume.restrict (Ioc (0:ℝ) 1)
  let h := U.indicator g
  have hu : μ U ≠ ∞ := clip_finite μ x r
  have hsub : U⊆B := inter_subset_right
  have hm : MeasurableSet U := measurableSet_ball.inter measurableSet_ball
  have hv : Convex ℝ U := (convex_ball _ _).inter (convex_ball _ _)
  have : IsFiniteMeasure ν := ⟨by simpa [ν] using hu.lt_top⟩
  have : IsFiniteMeasure T := by unfold T; infer_instance
  have : IsFiniteMeasure P := by unfold P; infer_instance
  have ih : Integrable h μ := (hi.mono_set hsub).integrable_indicator hm
  have mh : Measurable h := hg.indicator hm
  have nh : ∀ z, 0 ≤ h z := fun z => Set.indicator_nonneg (fun t _ => hn t) z
  let w := fun (z : E × E) (t : ℝ) => h ((1-t) • z.1 + t • z.2)
  have hprod : Integrable (Function.uncurry w) (P.prod T) := integrable_segments mh ih nh hu
  have hz : ∀ᵐ z : E × E ∂P, z.1 ∈ U ∧ z.2 ∈ U :=
    (quasiMeasurePreserving_fst.ae (ae_restrict_mem hm)).and
      (quasiMeasurePreserving_snd.ae (ae_restrict_mem hm))
  have hlo : ν ≤ μ.restrict B := Measure.restrict_mono hsub le_rfl
  unfold ChordMajorant at hline
  have hl := hline.filter_mono (ae_mono (Measure.prod_mono hlo hlo))
  apply le_of_mul_le_mul_left _ (clip_pos μ hx hr)
  refine (oscillation_le_pairs hu (hf.mono_set hsub)).trans ?_
  have hdd : (∫ z : E × E, ‖f z.2 - f z.1‖ ∂P) ≤
      ∫ z, 2*r * (∫ t, w z t ∂T) ∂P := by
    apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      (hprod.integral_prod_left.const_mul _)
    filter_upwards [hz,hl] with z hz hl
    have hdi : dist z.1 z.2 ≤ 2*r := by
      linarith [dist_triangle z.1 x z.2, mem_ball.mp hz.1.1, mem_ball.mp hz.2.1, dist_comm z.2 x]
    have heq : (∫ t in Ioc (0:ℝ) 1, g ((1-t) • z.1 + t • z.2)) = ∫ t, w z t ∂T := by
      apply integral_congr_ae
      filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
      exact (indicator_of_mem (hv hz.1 hz.2 (sub_nonneg.mpr ht.2) ht.1.le (by ring)) g).symm
    rw [heq] at hl
    exact hl.trans (mul_le_mul_of_nonneg_right hdi (integral_nonneg fun _ => nh _))
  refine hdd.trans ?_
  rw [integral_const_mul, integral_integral_swap hprod]
  have he : T.real univ = 1 := by simp [T, measureReal_restrict_apply, Real.volume_real_Ioc]
  have hbound : (∫ t, ∫ z, w z t ∂P ∂T) ≤
         μ.real U * (2 ^ finrank ℝ E * ∫ z, h z ∂μ) := by
    have he' (c : ℝ) : (∫ _t, c ∂T) = c := by rw [integral_const, he, one_smul]
    rw [← he' (μ.real U * (2 ^ finrank ℝ E * ∫ z, h z ∂μ))]
    apply integral_mono_of_nonneg (Eventually.of_forall fun _ => integral_nonneg fun _ => nh _)
      (integrable_const _)
    filter_upwards with t
    exact Elastic.Analysis.chord_density ih nh t hu (joint_chord mh ih nh hu t)
  have hint : (∫ z, h z ∂μ) = ∫ z in U, g z ∂μ := integral_indicator hm
  rw [hint] at hbound
  refine (mul_le_mul_of_nonneg_left hbound (by positivity : 0 ≤ 2*r)).trans_eq ?_
  unfold U
  ring

end Elastic.Good
