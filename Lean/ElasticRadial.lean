import ElasticWeight
import ElasticCommute
import Mathlib.Analysis.Calculus.FDeriv.Measurable

open MeasureTheory Metric Filter Set Topology
open scoped RealInnerProductSpace NNReal ENNReal
noncomputable section
namespace Elastic.Radial
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def det (u v : E → ℝ) (e f x : E) : ℝ :=
  fderiv ℝ u x e * fderiv ℝ v x f - fderiv ℝ u x f * fderiv ℝ v x e

def spin (u : E → ℝ) (e f x : E) : ℝ :=
  ⟪x,e⟫ * fderiv ℝ u x f - ⟪x,f⟫ * fderiv ℝ u x e

def tangent (u v : E → ℝ) (e f x : E) : ℝ :=
  ⟪x,e⟫^2 * fderiv ℝ v x f + ⟪x,f⟫^2 * fderiv ℝ u x e -
    ⟪x,e⟫*⟪x,f⟫*(fderiv ℝ u x f + fderiv ℝ v x e)

def tr (u v : E → ℝ) (e f x : E) : ℝ :=
  fderiv ℝ u x e + fderiv ℝ v x f

theorem expansion (u v : E → ℝ) (k : ℕ) (e f x : E)
    (hx : x ∈ ball (0:E) 1) (hu : DifferentiableAt ℝ u x) :
    det (fun y => weight k y * u y) v e f x =
    weight k x * det u v e f x - edge k x * u x * spin v e f x := by
  rw [mem_ball,dist_zero_right] at hx
  unfold det spin
  rw [weighted_partial hx hu,weighted_partial hx hu]
  ring

theorem deriv_le {u : E → ℝ} {K : ℝ≥0} (hu : LipschitzWith K u) (e x : E) :
    |fderiv ℝ u x e| ≤ K * ‖e‖ := by
  rw [← Real.norm_eq_abs]
  exact ((fderiv ℝ u x).le_opNorm e).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hu) (norm_nonneg _))

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

theorem outside (k : ℕ) (u v : E → ℝ) (e f : E) :
    (∫ x in ball (0:E) 1, det (fun y => weight k y * u y) v e f x ∂μ) =
    ∫ x, det (fun y => weight k y * u y) v e f x ∂μ := by
  apply setIntegral_eq_integral_of_ae_compl_eq_zero
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp
    (Measure.addHaar_sphere_of_ne_zero μ (0:E) one_ne_zero)] with x hx hy
  rw [mem_ball,dist_zero_right] at hy
  rw [mem_sphere,dist_zero_right] at hx
  unfold det
  rw [off_support ((le_of_not_gt hy).lt_of_ne (Ne.symm hx))]
  simp

theorem det_int {u v : E → ℝ} {K L : ℝ≥0} (hu : LipschitzWith K u)
    (hv : LipschitzWith L v) (e f : E) (k : ℕ) :
    IntegrableOn (fun x => weight k x * det u v e f x) (ball (0:E) 1) μ := by
  have hi : IsFiniteMeasure (μ.restrict (ball (0:E) 1)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  refine (integrable_const ((K:ℝ)*‖e‖*((L:ℝ)*‖f‖)+(K:ℝ)*‖f‖*((L:ℝ)*‖e‖))).mono' ?_ ?_
  · exact ((weight_lip k).continuous.measurable.mul
      (((measurable_fderiv_apply_const ℝ u e).mul (measurable_fderiv_apply_const ℝ v f)).sub
      ((measurable_fderiv_apply_const ℝ u f).mul
        (measurable_fderiv_apply_const ℝ v e)))).aestronglyMeasurable
  · filter_upwards with x
    rw [Real.norm_eq_abs,abs_mul,abs_of_nonneg (weight_mem k x).1]
    apply (mul_le_of_le_one_left (abs_nonneg _) (weight_mem k x).2).trans
    unfold det
    apply (abs_sub _ _).trans
    rw [abs_mul,abs_mul]
    exact add_le_add (mul_le_mul (deriv_le hu e x) (deriv_le hv f x) (abs_nonneg _) (by positivity))
      (mul_le_mul (deriv_le hu f x) (deriv_le hv e x) (abs_nonneg _) (by positivity))

/-- No trace of any first derivative on the sphere is required. -/
theorem weighted_minor {u v : E → ℝ} {K L : ℝ≥0} (hu : LipschitzWith K u)
    (hv : LipschitzWith L v) (e f : E) (k : ℕ)
    (du : ∀ᵐ x ∂μ, DifferentiableAt ℝ u x) (dv : ∀ᵐ x ∂μ, DifferentiableAt ℝ v x)
    (dp : ∀ᵐ x ∂μ, DifferentiableAt ℝ (fun y => weight k y * u y) x) :
    IntegrableOn (fun x => edge k x*u x*spin v e f x) (ball (0:E) 1) μ ∧
    (∫ x in ball (0:E) 1, weight k x*det u v e f x ∂μ) =
      ∫ x in ball (0:E) 1, edge k x*u x*spin v e f x ∂μ := by
  let p := fun x => weight k x * u x
  obtain ⟨M,hm⟩ := product_lip hu k
  have hs : HasCompactSupport p := (weight_support (E := E) k).mul_right
  have a := Elastic.Weak.commute_integrable μ p v e f hm hv hs dp dv
  have b := Elastic.Weak.commute_integrable μ p v f e hm hv hs dp dv
  have i : Integrable (det p v e f) μ := a.sub b
  have d0 : (∫ x in ball (0:E) 1, det p v e f x ∂μ) = 0 := by
    rw [outside μ k u v e f]
    unfold det
    rw [integral_sub a b, Elastic.Weak.commute μ p v e f hm hv hs dp dv, sub_self]
  have idet := det_int μ hu hv e f k
  have eq : (fun x => edge k x * u x * spin v e f x) =ᵐ[μ.restrict (ball (0:E) 1)]
      fun x => weight k x * det u v e f x - det p v e f x := by
    filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae du] with x hx hdx
    unfold p
    rw [expansion u v k e f x hx hdx,sub_sub_cancel]
  refine ⟨(idet.sub i.integrableOn).congr eq.symm,?_⟩
  rw [integral_congr_ae eq,integral_sub idet i.integrableOn,d0,sub_zero]


end Elastic.Radial
end
