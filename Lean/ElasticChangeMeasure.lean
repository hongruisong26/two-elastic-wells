import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Change of variables for a fixed real linear isomorphism. -/
noncomputable section
namespace Elastic.Change
open MeasureTheory Measure Filter Set Metric
open scoped ENNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- The positive volume multiplier of the forward image. -/
def jac (A : E ≃L[ℝ] E) : ℝ := |LinearMap.det A.toLinearEquiv.toLinearMap|

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem jac_pos (A : E ≃L[ℝ] E) : 0 < jac A :=
  abs_pos.mpr A.toLinearEquiv.isUnit_det'.ne_zero

theorem volume_image (A : E ≃L[ℝ] E) (U : Set E) :
    volume (A '' U) = ENNReal.ofReal (jac A) * volume U :=
  volume.addHaar_image_continuousLinearEquiv A U

theorem exists_volume_image (A : E ≃L[ℝ] E) :
    ∃ c : ℝ, 0 < c ∧ ∀ U : Set E, volume (A '' U) = ENNReal.ofReal c * volume U :=
  ⟨jac A,jac_pos A,volume_image A⟩

theorem map_symm (A : E ≃L[ℝ] E) :
    Measure.map A.symm volume = ENNReal.ofReal (jac A) • (volume : Measure E) := by
  ext s hs
  rw [Measure.map_apply A.symm.continuous.measurable hs, ← A.image_eq_preimage_symm s,
    volume_image, smul_apply,smul_eq_mul]

variable {Y : Type*} [NormedAddCommGroup Y]

theorem integral_image [NormedSpace ℝ Y] (A : E ≃L[ℝ] E) (U : Set E) (h : E → Y) :
    (∫ y in A '' U, h (A.symm y)) = jac A • (∫ x in U, h x) := by
  rw [A.image_eq_preimage_symm U]
  calc
    _ = ∫ x in U, h x ∂Measure.map A.symm volume :=
      (setIntegral_map_equiv A.symm.toHomeomorph.toMeasurableEquiv h U).symm
    _ = _ := by rw [map_symm,Measure.restrict_smul,integral_smul_measure,
      ENNReal.toReal_ofReal (jac_pos A).le]

theorem integrable_image (A : E ≃L[ℝ] E) (U : Set E) (h : E → Y) :
    IntegrableOn (fun y => h (A.symm y)) (A '' U) ↔ IntegrableOn h U := by
  rw [A.image_eq_preimage_symm U]
  calc
    _ ↔ IntegrableOn h U (Measure.map A.symm volume) :=
      (integrableOn_map_equiv A.symm.toHomeomorph.toMeasurableEquiv).symm
    _ ↔ _ := by
      rw [map_symm,IntegrableOn,Measure.restrict_smul,
        integrable_smul_measure (ENNReal.ofReal_pos.mpr (jac_pos A)).ne' ENNReal.ofReal_ne_top]
      rfl

theorem integral_preimage [NormedSpace ℝ Y] (A : E ≃L[ℝ] E) (V : Set E) (h : E → Y) :
    (∫ x in A ⁻¹' V, h (A x)) = jac A.symm • (∫ y in V, h y) := by
  simpa only [ContinuousLinearEquiv.image_eq_preimage_symm,
    ContinuousLinearEquiv.symm_symm] using integral_image A.symm V h

theorem integrable_preimage (A : E ≃L[ℝ] E) (V : Set E) (h : E → Y) :
    IntegrableOn (fun x => h (A x)) (A ⁻¹' V) ↔ IntegrableOn h V := by
  simpa only [ContinuousLinearEquiv.image_eq_preimage_symm,
    ContinuousLinearEquiv.symm_symm] using integrable_image A.symm V h

end Elastic.Change
