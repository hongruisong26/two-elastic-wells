import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Group.Integral

/-! Pulling Haar integrals on a positive-radius ball back to the unit ball. -/
noncomputable section
namespace Elastic.Similarity
open MeasureTheory Measure Set Metric

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable {Y : Type*} [NormedAddCommGroup Y]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem ball_indicator (z : E) {r : ℝ} (hr : 0 < r) (h : E → Y) :
    (ball (0:E) 1).indicator (fun x => h (z + r • x)) =
    (fun x => (ball z r).indicator h (z + r • x)) := by
  funext x
  have hm : z + r • x ∈ ball z r ↔ x ∈ ball (0:E) 1 := by
    rw [mem_ball,mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,Real.norm_eq_abs,
      abs_of_pos hr,dist_zero_right]
    exact (show r * ‖x‖ < r ↔ r * ‖x‖ < r * 1 by rw [mul_one]).trans
      (mul_lt_mul_iff_right₀ hr)
  by_cases hx : x ∈ ball (0:E) 1
  · rw [indicator_of_mem hx,indicator_of_mem (hm.mpr hx)]
  · rw [indicator_of_notMem hx,indicator_of_notMem (mt hm.mp hx)]

theorem scale_integrable (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (z : E) {r : ℝ} (hr : 0 < r) (h : E → Y) (hi : IntegrableOn h (ball z r) μ) :
    IntegrableOn (fun x => h (z + r • x)) (ball (0:E) 1) μ := by
  rw [← integrable_indicator_iff measurableSet_ball,ball_indicator z hr]
  have h1 := (integrable_indicator_iff measurableSet_ball).mpr hi
  have h2 : Integrable (fun x => (ball z r).indicator h (z + x)) μ :=
    (measurePreserving_add_left μ z).integrable_comp_of_integrable h1
  exact h2.comp_smul hr.ne'

theorem scale_integral [NormedSpace ℝ Y] (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (z : E) {r : ℝ} (hr : 0 < r) (h : E → Y) :
    (∫ x in ball (0:E) 1, h (z + r • x) ∂μ) =
      (r ^ Module.finrank ℝ E)⁻¹ • (∫ x in ball z r, h x ∂μ) := by
  rw [← integral_indicator measurableSet_ball,ball_indicator z hr]
  rw [Measure.integral_comp_smul_of_nonneg μ (fun x => (ball z r).indicator h (z + x)) r
        (hR := hr.le),integral_add_left_eq_self,integral_indicator measurableSet_ball]

theorem scale_average [NormedSpace ℝ Y] (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (z : E) {r : ℝ} (hr : 0 < r) (h : E → Y) :
    (⨍ x in ball (0:E) 1, h (z + r • x) ∂μ) = (⨍ x in ball z r, h x ∂μ) := by
  have hm := scale_integral μ z hr (fun _ => (1:ℝ))
  simp only [setIntegral_const,smul_eq_mul,mul_one] at hm
  have hp : 0 < (r ^ Module.finrank ℝ E)⁻¹ := inv_pos.mpr (pow_pos hr _)
  rw [setAverage_eq,setAverage_eq,scale_integral μ z hr,hm,mul_inv_rev,
      mul_smul,inv_smul_smul₀ hp.ne']

theorem scale (μ : Measure E) [Measure.IsAddHaarMeasure μ] (z : E) {r : ℝ} (hr : 0 < r) :
    ∃ α : ℝ, 0 < α ∧
      (∀ h : E → ℝ, (∫ x in ball (0:E) 1, h (z + r • x) ∂μ) =
        α * (∫ x in ball z r, h x ∂μ)) ∧
      (∀ h : E → ℝ, (⨍ x in ball (0:E) 1, h (z + r • x) ∂μ) =
        (⨍ x in ball z r, h x ∂μ)) ∧
      (∀ h : E → E, IntegrableOn h (ball z r) μ →
        IntegrableOn (fun x => h (z + r • x)) (ball (0:E) 1) μ) ∧
      (∀ h : E → E →L[ℝ] E, IntegrableOn h (ball z r) μ →
        IntegrableOn (fun x => h (z + r • x)) (ball (0:E) 1) μ) :=
  ⟨(r ^ Module.finrank ℝ E)⁻¹,inv_pos.mpr (pow_pos hr _),
    fun h => scale_integral μ z hr h,scale_average μ z hr,
    scale_integrable μ z hr,scale_integrable μ z hr⟩

end Elastic.Similarity
