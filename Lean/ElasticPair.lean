import ElasticRadial
import ElasticAE

open MeasureTheory Metric Filter Set Topology
open scoped RealInnerProductSpace NNReal ENNReal
noncomputable section
namespace Elastic.Radial
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

/-- The one-sided identity used for the determinant bound. -/
theorem radial_minor {u v : E → ℝ} {K L : ℝ≥0} (hu : LipschitzWith K u)
    (hv : LipschitzWith L v) (e f : E) (k : ℕ) :
    IntegrableOn (fun x => edge k x*u x*spin v e f x) (ball (0:E) 1) μ ∧
    (∫ x in ball (0:E) 1, weight k x*det u v e f x ∂μ) =
      ∫ x in ball (0:E) 1, edge k x*u x*spin v e f x ∂μ := by
  obtain ⟨M,hm⟩ := product_lip hu k
  exact weighted_minor μ hu hv e f k hu.ae_differentiableAt hv.ae_differentiableAt
    hm.ae_differentiableAt

/-- Equation (5), determinant, in the normalization 2kη = weight. -/
theorem radial_determinant {u v : E → ℝ} {K L : ℝ≥0} (hu : LipschitzWith K u)
    (hv : LipschitzWith L v) (e f : E) (k : ℕ) :
    2 * (∫ x in ball (0:E) 1, weight k x*det u v e f x ∂μ) =
      ∫ x in ball (0:E) 1, edge k x * (u x*spin v e f x - v x*spin u e f x) ∂μ := by
  obtain ⟨i,h⟩ := radial_minor μ hu hv e f k
  obtain ⟨i',h'⟩ := radial_minor μ hv hu e f k
  have swap : (fun x => weight k x * det v u e f x) =
      fun x => -(weight k x * det u v e f x) := by
    funext x
    unfold det
    ring
  have factor : (fun x => edge k x * (u x*spin v e f x - v x*spin u e f x)) =
      fun x => edge k x*u x*spin v e f x - edge k x*v x*spin u e f x := by
    funext x
    ring
  rw [factor,integral_sub i i',← h,← h',swap,integral_neg]
  ring

/-- Equation (5), trace. The coordinates play the role of the
undifferentiated factor in two applications of the same identity. -/
theorem radial_trace {u v : E → ℝ} {K L : ℝ≥0} (hu : LipschitzWith K u)
    (hv : LipschitzWith L v) {e f : E} (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (ho : ⟪e,f⟫ = 0) (k : ℕ) :
    IntegrableOn (fun x => edge k x * tangent u v e f x) (ball (0:E) 1) μ ∧
    (∫ x in ball (0:E) 1, weight k x * tr u v e f x ∂μ) =
      ∫ x in ball (0:E) 1, edge k x * tangent u v e f x ∂μ := by
  let A := innerSL ℝ e
  let B := innerSL ℝ f
  obtain ⟨i,h⟩ := radial_minor μ A.lipschitzWith hv e f k
  obtain ⟨i',h'⟩ := radial_minor μ B.lipschitzWith hu f e k
  have lhs : (fun x => weight k x * tr u v e f x) =
      fun x => weight k x * det A v e f x + weight k x * det B u f e x := by
    funext x
    unfold tr det
    rw [A.hasFDerivAt.fderiv,B.hasFDerivAt.fderiv]
    have ho' : ⟪f,e⟫ = 0 := (real_inner_comm _ _).trans ho
    simp [A,B,he,hf,ho,ho']
    ring
  have rhs : (fun x => edge k x * tangent u v e f x) =
      fun x => edge k x * A x * spin v e f x + edge k x * B x * spin u f e x := by
    funext x
    change _ = edge k x * ⟪e,x⟫ * spin v e f x + edge k x * ⟪f,x⟫ * spin u f e x
    rw [real_inner_comm x e,real_inner_comm x f]
    unfold tangent spin
    ring
  rw [lhs,rhs]
  refine ⟨i.add i',?_⟩
  rw [integral_add (det_int μ A.lipschitzWith hv e f k) (det_int μ B.lipschitzWith hu f e k),
    integral_add i i',h,h']

end Elastic.Radial
end
