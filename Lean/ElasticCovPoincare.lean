import ElasticKornSquare
import ElasticCov

/-! Pairwise Poincaré estimate from the square chord inequality. -/
noncomputable section
namespace Elastic.Covariance
open MeasureTheory Measure Filter Set Metric Module Elastic.Radial
open scoped ENNReal NNReal Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
local notation "B" => ball (0:E) 1

theorem pair_poincare (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {v : E → E} {C : ℝ≥0} (hv : LipschitzWith C v) (R : E →L[ℝ] E) :
    (∫ z : E × E, ‖(R z.2 - v z.2) - (R z.1 - v z.1)‖ ^ 2
      ∂(μ.restrict B).prod (μ.restrict B)) ≤
      4 * (μ.real B * (2 ^ finrank ℝ E * ∫ x in B, ‖R - fderiv ℝ v x‖ ^ 2 ∂μ)) := by
  let b := fun x => ‖R - fderiv ℝ v x‖ ^ 2
  let f := (B).indicator b
  let N := toMeasurable μ {x | ¬ DifferentiableAt ℝ v x}
  have hm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN : μ N = 0 := by
    unfold N
    rw [measure_toMeasurable]
    exact ae_iff.mp hv.ae_differentiableAt
  have hd (x : E) (hx : x ∈ B) (hn : x ∉ N) :
      ∃ D : E →L[ℝ] E, HasFDerivAt (fun y => R y - v y) D x ∧ ‖D‖ ^ 2 ≤ f x := by
    have hx' : DifferentiableAt ℝ v x := by
      by_contra h
      exact hn (subset_toMeasurable μ _ h)
    exact ⟨R - fderiv ℝ v x,R.hasFDerivAt.sub hx'.hasFDerivAt,
      (indicator_of_mem hx b).symm.le⟩
  have mf : Measurable f :=
    ((measurable_const.sub (measurable_fderiv ℝ v)).norm.pow_const 2).indicator
      measurableSet_ball
  have hi : Integrable f μ :=
    (integrable_indicator_iff measurableSet_ball).mpr (energy_grad_integrable μ hv R)
  have hn (x : E) : 0 ≤ f x := by
    by_cases hx : x ∈ B
    · rw [show f x = b x from indicator_of_mem hx b]
      exact sq_nonneg _
    · exact (indicator_of_notMem hx b).symm.le
  have hb (x : E) : ‖f x‖ ≤ (‖R‖ + (C:ℝ)) ^ 2 := by
    rw [Real.norm_of_nonneg (hn x)]
    by_cases hx : x ∈ B
    · rw [show f x = b x from indicator_of_mem hx b]
      exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le R _).trans
        (add_le_add le_rfl (norm_fderiv_le_of_lipschitz ℝ hv))) 2
    · rw [show f x = 0 from indicator_of_notMem hx b]
      exact sq_nonneg _
  have ht := Elastic.Korn.square_difference (R.lipschitzWith.sub hv).lipschitzOnWith
    hm hN hd mf hi hn hb
  have he : (∫ x, f x ∂μ) = (∫ x in B, ‖R - fderiv ℝ v x‖ ^ 2 ∂μ) :=
    integral_indicator measurableSet_ball
  rw [he] at ht
  exact ht

end Elastic.Covariance
