import ElasticEnergy
import ElasticLine

/-! A one-sided variant of ElasticKornSquare. The undistorted
squared chord length is retained through the line integration, so only
the excess is charged to the distance from rotations. -/

open MeasureTheory Metric Filter Set Module Elastic.Rank Elastic.Good Elastic.Radial Elastic.Analysis
open scoped RealInnerProductSpace Topology ENNReal NNReal
noncomputable section
namespace Elastic.PairGain

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]

open MeasureTheory.Measure
omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem excess_ftc {x y : E} {v : E → E} {f : E → ℝ} {K : ℝ≥0}
    (hx : x ∈ ball (0 : E) 1) (hy : y ∈ ball (0 : E) 1)
    (hv : LipschitzOnWith K v (ball (0 : E) 1))
    (hn : ∀ x, 0 ≤ f x) (hi : IntegrableOn (fun t => f (arc x y t)) (Set.Ioc 0 1))
    (hd : ∀ᵐ t : ℝ ∂volume, t ∈ Set.Ioc 0 1 →
      ∃ D : E →L[ℝ] E, HasFDerivAt v D (arc x y t) ∧
        ‖D‖ ^ 2 ≤ 1 + f (arc x y t)) :
    max (‖v y - v x‖ ^ 2 - ‖y - x‖ ^ 2) 0 ≤ 4 * ∫ t in Set.Ioc (0 : ℝ) 1, f (arc x y t) := by
  let g := fun t => ⟪v y - v x, v (arc x y t)⟫
  have hm : Set.MapsTo (arc x y) (Set.uIcc 0 1) (ball (0 : E) 1) := by
    rw [Set.uIcc_of_le zero_le_one]
    intro t ht
    rw [arc_eq]
    exact convex_ball _ _ hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hg : AbsolutelyContinuousOnInterval g 0 1 := by
    have hl := (LipschitzWith.const (α := ℝ) x).add
      (ContinuousLinearMap.toSpanSingleton ℝ (y - x)).lipschitzWith
    exact (((innerSL ℝ (v y - v x)).lipschitzWith.lipschitzOnWith).comp
      (hv.comp hl.lipschitzOnWith hm) (Set.mapsTo_univ _ _)).absolutelyContinuousOnInterval
  have h1 : ⟪v y - v x, v y - v x⟫ = ∫ t in Set.Ioc (0 : ℝ) 1, deriv g t := by
    rw [← intervalIntegral.integral_of_le zero_le_one, hg.integral_deriv_eq_sub]
    rw [inner_sub_right]
    simp [g, arc]
  let T := volume.restrict (Set.Ioc (0:ℝ) 1)
  have : IsFiniteMeasure T := by unfold T; infer_instance
  let d := ‖v y - v x‖
  rw [real_inner_self_eq_norm_sq] at h1
  have h2 : d ^ 2 ≤ ∫ t, (d ^ 2 + ‖y-x‖ ^ 2) / 2 + 2 * f (arc x y t) ∂T := by
    have ht := norm_integral_le_integral_norm (μ := T) (deriv g)
    change d ^ 2 = ∫ t, deriv g t ∂T at h1
    rw [← h1,Real.norm_of_nonneg (sq_nonneg _)] at ht
    refine ht.trans ?_
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      ((integrable_const (μ := T) _).add (hi.const_mul 2))
    filter_upwards [ae_restrict_of_ae hd, ae_restrict_mem measurableSet_Ioc] with t h ht
    obtain ⟨D, hD, hb⟩ := h ht
    have hA : HasDerivAt (arc x y) (y - x) t := by
      simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const (y - x)).const_add x
    have h' : HasDerivAt g ⟪v y - v x, D (y - x)⟫ t := by
      simpa only [inner_zero_left, add_zero] using!
        (hasDerivAt_const t (v y - v x)).inner ℝ (hD.comp_hasDerivAt t hA)
    change ‖deriv g t‖ ≤ (d ^ 2 + ‖y-x‖ ^ 2) / 2 + 2 * f (arc x y t)
    rw [h'.deriv, Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have hxy : ‖y-x‖ ≤ 2 := by
      rw [mem_ball,dist_zero_right] at hx hy
      linarith [norm_sub_le y x]
    have hsq : ‖D (y-x)‖ ^ 2 ≤ ‖y-x‖ ^ 2 + 4 * f (arc x y t) := by
      calc
        _ ≤ (‖D‖ * ‖y-x‖) ^ 2 :=
          pow_le_pow_left₀ (norm_nonneg _) (D.le_opNorm _) 2
        _ ≤ (1 + f (arc x y t)) * ‖y-x‖ ^ 2 := by
          rw [mul_pow]
          exact mul_le_mul_of_nonneg_right hb (sq_nonneg _)
        _ ≤ _ := by
          rw [add_mul,one_mul,mul_comm (f _)]
          exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
            (by nlinarith only [hxy, norm_nonneg (y-x)]) (hn _))
    change d * ‖D (y-x)‖ ≤ _
    nlinarith only [hsq, sq_nonneg (d - ‖D (y-x)‖)]
  have hT : T.real univ = 1 := by simp [T,measureReal_restrict_apply,Real.volume_real_Ioc]
  rw [integral_add (integrable_const _) (hi.const_mul 2), integral_const, hT, one_smul,
    integral_const_mul] at h2
  change max (d ^ 2 - ‖y-x‖ ^ 2) 0 ≤ 4 * ∫ t, f (arc x y t) ∂T
  exact max_le (by linarith only [h2])
    (mul_nonneg (by norm_num) (integral_nonneg (fun _ => hn _)))

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- Bounded measurable integrands composed with the affine chord map on finite measures. -/
private theorem bounded_pullback {A : Type*} [MeasurableSpace A] {ν : Measure A}
    [IsFiniteMeasure ν] {g : A → E} (hg : Measurable g) {f : E → ℝ}
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C) :
    Integrable (fun a => f (g a)) ν :=
  (integrable_const C).mono' (hf.comp hg).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => hb _)

/-- The integrated chord inequality on a unit ball, without normalization.
    For the application, f bounds the excess of the squared norm of the derivative,
    and N is the measurable exceptional null set in Rademacher's theorem. -/
theorem excess_on_pairs {v : E → E} {f : E → ℝ} {K : ℝ≥0} {N : Set E} {C : ℝ}
    (hv : LipschitzOnWith K v (ball (0 : E) 1))
    (hm : MeasurableSet N) (hN : μ N = 0)
    (hder : ∀ u ∈ ball (0 : E) 1, u ∉ N →
      ∃ D : E →L[ℝ] E, HasFDerivAt v D u ∧ ‖D‖ ^ 2 ≤ 1 + f u)
    (hf : Measurable f) (hi : Integrable f μ) (hn : ∀ x, 0 ≤ f x) (hb : ∀ x, ‖f x‖ ≤ C) :
    (∫ z : E × E, max (‖v z.1 - v z.2‖ ^ 2 - ‖z.1 - z.2‖ ^ 2) 0
      ∂(μ.restrict (ball (0 : E) 1)).prod (μ.restrict (ball (0 : E) 1))) ≤
    4 * (μ.real (ball (0 : E) 1) * (2 ^ finrank ℝ E * ∫ x, f x ∂μ)) := by
  let B := ball (0 : E) 1
  let U := μ.restrict B
  let P := U.prod U
  let I := Set.Ioc (0 : ℝ) 1
  let T := volume.restrict I
  have hB : μ B ≠ ∞ := measure_ball_lt_top.ne
  have : IsFiniteMeasure U := ⟨by simpa [U] using hB.lt_top⟩
  have : IsFiniteMeasure T := by unfold T I; infer_instance
  have : IsFiniteMeasure P := by unfold P; infer_instance
  let w := fun (z : E × E) (t : ℝ) => f (arc z.1 z.2 t)
  have hprod : Integrable (Function.uncurry w) (P.prod T) :=
    bounded_pullback (g := fun p : (E × E) × ℝ => arc p.1.1 p.1.2 p.2)
      (by unfold arc; fun_prop) hf hb
  have hz : ∀ᵐ z : E × E ∂P, z.1 ∈ B ∧ z.2 ∈ B :=
    (quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_ball)).and
      (quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_ball))
  have hline : (∫ z : E × E, max (‖v z.1 - v z.2‖ ^ 2 - ‖z.1 - z.2‖ ^ 2) 0 ∂P) ≤
      ∫ z, 4 * (∫ t, w z t ∂T) ∂P := by
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => le_max_right _ _)
      (hprod.integral_prod_left.const_mul _)
    filter_upwards [hz, null_on_chords (U := B) hm hN, hprod.prod_right_ae] with z hz hnull hw
    rw [norm_sub_rev (v z.1) (v z.2),norm_sub_rev z.1 z.2]
    apply excess_ftc hz.1 hz.2 hv hn hw
    filter_upwards [hnull] with t ht
    intro hti
    apply hder _ _ ht
    rw [arc_eq]
    exact convex_ball _ _ hz.1 hz.2 (sub_nonneg.mpr hti.2) hti.1.le (by ring)
  refine hline.trans ?_
  rw [integral_const_mul, integral_integral_swap hprod]
  apply mul_le_mul_of_nonneg_left _ (by norm_num)
  have he : T.real Set.univ = 1 := by
    simp [T, I, measureReal_restrict_apply, Real.volume_real_Ioc]
  have he' (r : ℝ) : (∫ _t, r ∂T) = r := by rw [integral_const, he, one_smul]
  rw [← he' (μ.real B * (2 ^ finrank ℝ E * ∫ x, f x ∂μ))]
  apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => hn _)
    (integrable_const _)
  filter_upwards with t
  change (∫ z, f (arc z.1 z.2 t) ∂P) ≤ _
  simp only [arc_eq]
  apply chord_density hi hn t hB
  exact bounded_pullback (g := fun z : E × E => (1-t) • z.1 + t • z.2) (by fun_prop) hf hb



local notation "B" => ball (0:E) 1

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem rotation_norm {Q : E →L[ℝ] E} (hQ : Q ∈ SO E) : ‖Q‖ ≤ 1 := by
  refine Q.opNorm_le_bound zero_le_one fun x => ?_
  rw [hQ.2,one_mul]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem expansion_bound {A : E →L[ℝ] E} {L : ℝ≥0} (h : ‖A‖ ≤ L) :
    ‖A‖ ^ 2 ≤ 1 + ((L:ℝ)+1)*infDist A (SO E) := by
  have hd : ‖A‖ - 1 ≤ infDist A (SO E) := by
    apply (le_infDist Elastic.Sign.SO_nonempty).mpr
    intro Q hQ
    rw [dist_eq_norm]
    exact (sub_le_sub_left (rotation_norm hQ) _).trans (norm_sub_norm_le A Q)
  have hk := mul_le_mul_of_nonneg_left hd (show 0 ≤ ‖A‖ + 1 by positivity)
  have hj := mul_le_mul_of_nonneg_right (add_le_add_left h (1:ℝ)) (show 0 ≤ infDist A (SO E) from infDist_nonneg)
  linarith only [hk,hj]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem cost_bound {A : E →L[ℝ] E} {L : ℝ≥0} (h : ‖A‖ ≤ L) :
    infDist A (SO E) ≤ (L:ℝ)+1 := by
  obtain ⟨Q,hQ⟩ := (Elastic.Sign.SO_nonempty : (SO E).Nonempty)
  exact (infDist_le_dist_of_mem hQ).trans (by
    rw [dist_eq_norm]
    exact (norm_sub_le _ _).trans (add_le_add h (rotation_norm hQ)))

theorem expansion (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {v : E → E} {L : ℝ≥0} (hv : LipschitzWith L v) :
    (∫ z : E × E, max (‖v z.1-v z.2‖ ^ 2 - ‖z.1-z.2‖ ^ 2) 0 ∂(μ.restrict B).prod (μ.restrict B)) ≤
      (4 * μ.real B * 2 ^ finrank ℝ E * ((L:ℝ)+1)) *
        (∫ x in B, infDist (fderiv ℝ v x) (SO E) ∂μ) := by
  let F := fderiv ℝ v
  let b := fun x => ((L:ℝ)+1)*infDist (F x) (SO E)
  let f := (B).indicator b
  let N := toMeasurable μ {x | ¬ DifferentiableAt ℝ v x}
  have hm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN : μ N = 0 := by
    unfold N
    rw [measure_toMeasurable]
    exact ae_iff.mp hv.ae_differentiableAt
  have hd (x : E) (hx : x ∈ B) (hn : x ∉ N) :
      ∃ D : E →L[ℝ] E, HasFDerivAt v D x ∧ ‖D‖ ^ 2 ≤ 1 + f x := by
    have hx' : DifferentiableAt ℝ v x := by
      by_contra h
      exact hn (subset_toMeasurable μ _ h)
    rw [show f x = b x from indicator_of_mem hx b]
    exact ⟨F x,hx'.hasFDerivAt,expansion_bound (norm_fderiv_le_of_lipschitz ℝ hv)⟩
  have mf : Measurable f :=
    (measurable_const.mul ((continuous_infDist_pt (SO E)).measurable.comp
      (measurable_fderiv ℝ v))).indicator measurableSet_ball
  have : IsFiniteMeasure (μ.restrict B) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have iro : IntegrableOn (fun x => infDist (F x) (SO E)) B μ :=
    Elastic.Bridge.distance_integrable (derivative_integrable hv) Elastic.Sign.SO_nonempty
  have hi : Integrable f μ :=
    (integrable_indicator_iff measurableSet_ball).mpr (iro.const_mul _)
  have hn (x : E) : 0 ≤ f x := by
    by_cases hx : x ∈ B
    · rw [show f x = b x from indicator_of_mem hx b]
      exact mul_nonneg (by positivity) infDist_nonneg
    · exact (indicator_of_notMem hx b).symm.le
  have hb (x : E) : ‖f x‖ ≤ ((L:ℝ)+1) * ((L:ℝ)+1) := by
    rw [Real.norm_of_nonneg (hn x)]
    by_cases hx : x ∈ B
    · rw [show f x = b x from indicator_of_mem hx b]
      exact mul_le_mul_of_nonneg_left (cost_bound (norm_fderiv_le_of_lipschitz ℝ hv))
        (by positivity)
    · rw [show f x = 0 from indicator_of_notMem hx b]
      positivity
  refine (excess_on_pairs hv.lipschitzOnWith hm hN hd mf hi hn hb).trans_eq ?_
  unfold f b F
  rw [integral_indicator measurableSet_ball,integral_const_mul]
  ring

end Elastic.PairGain
