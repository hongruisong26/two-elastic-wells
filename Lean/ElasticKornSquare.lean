import ElasticRigidMetric
import ElasticUniform

open MeasureTheory Metric Filter Set Module Elastic.Rank Elastic.Good Elastic.Radial Elastic.Analysis
open scoped RealInnerProductSpace Topology ENNReal NNReal
noncomputable section
namespace Elastic.Korn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]




open MeasureTheory.Measure
omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem chord_square_ftc {x y : E} {v : E → E} {f : E → ℝ} {K : ℝ≥0}
    (hx : x ∈ ball (0 : E) 1) (hy : y ∈ ball (0 : E) 1)
    (hv : LipschitzOnWith K v (ball (0 : E) 1))
    (hi : IntegrableOn (fun t => f (arc x y t)) (Set.Ioc 0 1))
    (hd : ∀ᵐ t : ℝ ∂volume, t ∈ Set.Ioc 0 1 →
      ∃ D : E →L[ℝ] E, HasFDerivAt v D (arc x y t) ∧
        ‖D‖ ^ 2 ≤ f (arc x y t)) :
    ‖v y - v x‖ ^ 2 ≤ 4 * ∫ t in Set.Ioc (0 : ℝ) 1, f (arc x y t) := by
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
  have h2 : d ^ 2 ≤ ∫ t, d ^ 2 / 2 + 2 * f (arc x y t) ∂T := by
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
    change ‖deriv g t‖ ≤ d ^ 2 / 2 + 2 * f (arc x y t)
    rw [h'.deriv, Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    have hxy : ‖y-x‖ ≤ 2 := by
      rw [mem_ball,dist_zero_right] at hx hy
      linarith [norm_sub_le y x]
    have hbd := (D.le_opNorm (y-x)).trans (mul_le_mul_of_nonneg_left hxy (norm_nonneg D))
    refine (mul_le_mul_of_nonneg_left hbd (show 0 ≤ d from norm_nonneg _)).trans ?_
    nlinarith only [hb, sq_nonneg (d - 2 * ‖D‖)]
  have hT : T.real univ = 1 := by simp [T,measureReal_restrict_apply,Real.volume_real_Ioc]
  rw [integral_add (integrable_const _) (hi.const_mul 2), integral_const, hT, one_smul,
    integral_const_mul] at h2
  change d ^ 2 ≤ 4 * ∫ t, f (arc x y t) ∂T
  linarith only [h2]

omit [NormedAddCommGroup E] [InnerProductSpace ℝ E] [BorelSpace E] [FiniteDimensional ℝ E] in
/-- Bounded measurable integrands composed with the affine chord map on finite measures. -/
private theorem bounded_pullback {A : Type*} [MeasurableSpace A] {ν : Measure A}
    [IsFiniteMeasure ν] {g : A → E} (hg : Measurable g) {f : E → ℝ}
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, ‖f x‖ ≤ C) :
    Integrable (fun a => f (g a)) ν :=
  (integrable_const C).mono' (hf.comp hg).aestronglyMeasurable
    (Filter.Eventually.of_forall fun _ => hb _)

/-- The integrated chord inequality on a unit ball, without normalization.
    For the application, f is the squared norm of the derivative, zero-extended,
    and N is the measurable exceptional null set in Rademacher's theorem. -/
theorem square_difference {v : E → E} {f : E → ℝ} {K : ℝ≥0} {N : Set E} {C : ℝ}
    (hv : LipschitzOnWith K v (ball (0 : E) 1))
    (hm : MeasurableSet N) (hN : μ N = 0)
    (hder : ∀ u ∈ ball (0 : E) 1, u ∉ N →
      ∃ D : E →L[ℝ] E, HasFDerivAt v D u ∧ ‖D‖ ^ 2 ≤ f u)
    (hf : Measurable f) (hi : Integrable f μ) (hn : ∀ x, 0 ≤ f x) (hb : ∀ x, ‖f x‖ ≤ C) :
    (∫ z : E × E, ‖v z.2 - v z.1‖ ^ 2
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
  have hline : (∫ z : E × E, ‖v z.2 - v z.1‖ ^ 2 ∂P) ≤
      ∫ z, 4 * (∫ t, w z t ∂T) ∂P := by
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => sq_nonneg _)
      (hprod.integral_prod_left.const_mul _)
    filter_upwards [hz, null_on_chords (U := B) hm hN, hprod.prod_right_ae] with z hz hnull hw
    apply chord_square_ftc hz.1 hz.2 hv hw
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
end Elastic.Korn
