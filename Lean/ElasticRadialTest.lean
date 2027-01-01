import ElasticRadialTestVector

open MeasureTheory Filter Set Metric Topology Module Elastic.Radial
open scoped RealInnerProductSpace NNReal ENNReal
noncomputable section
namespace Elastic.RadialTest

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    [Fintype ι] (b : OrthonormalBasis ι ℝ E)
local notation "B" => ball (0:E) 1
local notation "N" => (finrank ℝ E : ℝ)

variable {v : E → E} {C : ℝ≥0}

theorem weighted (hv : LipschitzWith C v) (i : ι) :
    (∫ x in B, (1 - ‖x‖ ^ 2) • fderiv ℝ v x (b i) ∂μ) =
      (2:ℝ) • (∫ x in B, ⟪x,b i⟫ • v x ∂μ) :=
  weighted_dir μ hv (b i)

/-- First radial identity, in any direction. Neither normalization of
    Haar measure nor a boundary trace of the derivative is required. -/
theorem identity_dir (hv : LipschitzWith C v) (e : E) :
    (2 / (N+2)) • (∫ x in B, fderiv ℝ v x e ∂μ) -
      (2:ℝ) • (∫ x in B, ⟪x,e⟫ • v x ∂μ) =
    (N+2)⁻¹ • (∫ x in B, (2 * ⟪x,e⟫) • fderiv ℝ v x x -
      (1 - ‖x‖ ^ 2) • fderiv ℝ v x e ∂μ) := by
  rw [field μ hv e,weighted_dir μ hv e,smul_sub,smul_smul,smul_smul,
    inv_mul_cancel₀ (show N + 2 ≠ 0 by positivity),one_smul,div_eq_mul_inv,mul_comm (2:ℝ)]

theorem identity (hv : LipschitzWith C v) (i : ι) :
    (2 / (N+2)) • (∫ x in B, fderiv ℝ v x (b i) ∂μ) -
      (2:ℝ) • (∫ x in B, ⟪x,b i⟫ • v x ∂μ) =
    (N+2)⁻¹ • (∫ x in B, (2 * ⟪x,b i⟫) • fderiv ℝ v x x -
      (1 - ‖x‖ ^ 2) • fderiv ℝ v x (b i) ∂μ) :=
  identity_dir μ hv (b i)

end Elastic.RadialTest
