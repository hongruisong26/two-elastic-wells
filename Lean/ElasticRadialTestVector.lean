import ElasticRadialTestScalar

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

/-- At a point of Fréchet differentiability the same identity works in
    all directions, including a test field that depends on x. -/
theorem project_ae (hv : LipschitzWith C v) (p : E →L[ℝ] ℝ) :
    ∀ᵐ x ∂μ.restrict B, ∀ e : E,
      fderiv ℝ (p ∘ v) x e = p (fderiv ℝ v x e) := by
  have hd : ∀ᵐ x ∂μ, DifferentiableAt ℝ v x := hv.ae_differentiableAt
  filter_upwards [ae_restrict_of_ae hd] with x hx e
  rw [(p.hasFDerivAt.comp x hx.hasFDerivAt).fderiv]
  rfl

/-- Integration by parts against the radial quadratic, vector-valued
    version, without imposing any regularity at the sphere. -/
theorem weighted_dir (hv : LipschitzWith C v) (e : E) :
    (∫ x in B, (1 - ‖x‖ ^ 2) • fderiv ℝ v x e ∂μ) =
      (2:ℝ) • (∫ x in B, ⟪x,e⟫ • v x ∂μ) := by
  refine ext_inner_left ℝ ?_
  intro z
  let p := innerSL ℝ z
  change p (∫ x in B, (1 - ‖x‖ ^ 2) • fderiv ℝ v x e ∂μ) =
    p ((2:ℝ) • (∫ x in B, ⟪x,e⟫ • v x ∂μ))
  rw [map_smul,smul_eq_mul,← p.integral_comp_comm (weight_integrable μ hv e),
    ← p.integral_comp_comm (moment_integrable μ hv e)]
  have h := scalar_weighted μ (p.lipschitzWith.comp hv) e
  simp only [map_smul,smul_eq_mul]
  refine Eq.trans (integral_congr_ae ?_) h
  filter_upwards [project_ae μ hv p] with x hx
  rw [hx]

/-- The unnormalized tangential-field identity. -/
theorem field (hv : LipschitzWith C v) (e : E) :
    (∫ x in B, (2 * ⟪x,e⟫) • fderiv ℝ v x x -
      (1 - ‖x‖ ^ 2) • fderiv ℝ v x e ∂μ) =
    (2:ℝ) • (∫ x in B, fderiv ℝ v x e ∂μ) -
      (N+2) • (∫ x in B, (1 - ‖x‖ ^ 2) • fderiv ℝ v x e ∂μ) := by
  refine ext_inner_left ℝ ?_
  intro z
  let p := innerSL ℝ z
  change p (∫ x in B, (2 * ⟪x,e⟫) • fderiv ℝ v x x -
      (1 - ‖x‖ ^ 2) • fderiv ℝ v x e ∂μ) = p ((2:ℝ) • (∫ x in B, fderiv ℝ v x e ∂μ) -
      (N+2) • (∫ x in B, (1 - ‖x‖ ^ 2) • fderiv ℝ v x e ∂μ))
  rw [map_sub,map_smul,map_smul,smul_eq_mul,smul_eq_mul,
    ← p.integral_comp_comm (field_integrable μ hv e),
    ← p.integral_comp_comm (dir_integrable μ hv e),
    ← p.integral_comp_comm (weight_integrable μ hv e)]
  have h := scalar_field μ (p.lipschitzWith.comp hv) e
  have he := project_ae μ hv p
  simp only [map_smul,map_sub,smul_eq_mul]
  refine Eq.trans (integral_congr_ae ?_) (h.trans ?_)
  · filter_upwards [he] with x hx
    rw [hx,hx]
  · congr 2
    · apply integral_congr_ae
      filter_upwards [he] with x hx
      rw [hx]
    · apply integral_congr_ae
      filter_upwards [he] with x hx
      rw [hx]

end Elastic.RadialTest
