import ElasticPair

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

/-- Scalar integration by parts against the Lipschitz function
    max(1 - ‖x‖², 0). No boundary derivative of u enters the formula. -/
theorem scalar_weighted {u : E → ℝ} {C : ℝ≥0} (hu : LipschitzWith C u) (e : E) :
    (∫ x in B, (1 - ‖x‖ ^ 2) * fderiv ℝ u x e ∂μ) =
      2 * (∫ x in B, ⟪x,e⟫ * u x ∂μ) := by
  have hp := Elastic.Weak.parts μ (weight 1) u e (weight_lip 1) hu (weight_support 1)
    (weight_lip 1).ae_differentiableAt hu.ae_differentiableAt
  have h₁ : (∫ x, fderiv ℝ (weight 1) x e * u x ∂μ) =
      -(2 * (∫ x in B, ⟪x,e⟫ * u x ∂μ)) := by
    have ho : (∫ x in B, fderiv ℝ (weight 1) x e * u x ∂μ) =
        ∫ x, fderiv ℝ (weight 1) x e * u x ∂μ := by
      apply setIntegral_eq_integral_of_ae_compl_eq_zero
      filter_upwards [measure_eq_zero_iff_ae_notMem.mp
        (Measure.addHaar_sphere_of_ne_zero μ (0:E) one_ne_zero)] with x hx hy
      rw [mem_ball,dist_zero_right] at hy
      rw [mem_sphere,dist_zero_right] at hx
      have hz := off_support ((le_of_not_gt hy).lt_of_ne (Ne.symm hx)) 1 (fun _ => 1)
      simp only [mul_one] at hz
      rw [hz]
      simp
    rw [← ho,← integral_const_mul,← integral_neg]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [mem_ball,dist_zero_right] at hx
    rw [(weight_deriv 1 hx).2 e]
    simp [edge,mul_assoc]
  have h₂ : (∫ x, weight 1 x * fderiv ℝ u x e ∂μ) =
      ∫ x in B, (1 - ‖x‖ ^ 2) * fderiv ℝ u x e ∂μ := by
    have ho : (∫ x in B, weight 1 x * fderiv ℝ u x e ∂μ) =
        ∫ x, weight 1 x * fderiv ℝ u x e ∂μ := by
      apply setIntegral_eq_integral_of_ae_compl_eq_zero
      filter_upwards with x h
      rw [mem_ball,dist_zero_right] at h
      rw [weight_out 1 (le_of_not_gt h), zero_mul]
    rw [← ho]
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [mem_ball,dist_zero_right] at hx
    rw [weight_in 1 hx.le,pow_one]
  rw [h₁,h₂,neg_inj] at hp
  exact hp.symm

/-- Arbitrary continuous vector test directions, in particular the
    polynomial fields in both radial identities, are integrable. -/
theorem test_integrable {v : E → E} {C : ℝ≥0} (hv : LipschitzWith C v)
    {d : E → E} (hd : Continuous d) :
    IntegrableOn (fun x => fderiv ℝ v x (d x)) B μ := by
  have hi : IntegrableOn d B μ := (hd.continuousOn.integrableOn_compact
    (isCompact_closedBall (0:E) 1)).mono_set ball_subset_closedBall
  have hm : Measurable (fun x => fderiv ℝ v x (d x)) := by
    have hc : Continuous (fun z : (E →L[ℝ] E) × E => z.1 z.2) := by fun_prop
    exact hc.measurable.comp ((measurable_fderiv ℝ v).prodMk hd.measurable)
  refine (hi.norm.const_mul (C:ℝ)).mono' hm.aestronglyMeasurable ?_
  filter_upwards with x
  exact (fderiv ℝ v x).le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ hv) _

theorem dir_integrable {v : E → E} {C : ℝ≥0} (hv : LipschitzWith C v) (e : E) :
    IntegrableOn (fun x => fderiv ℝ v x e) B μ :=
  test_integrable μ hv continuous_const

theorem moment_integrable {v : E → E} {C : ℝ≥0} (hv : LipschitzWith C v) (e : E) :
    IntegrableOn (fun x => ⟪x,e⟫ • v x) B μ :=
  (((continuous_id.inner continuous_const).smul hv.continuous).continuousOn.integrableOn_compact
    (isCompact_closedBall (0:E) 1)).mono_set ball_subset_closedBall

theorem weight_integrable {v : E → E} {C : ℝ≥0} (hv : LipschitzWith C v) (e : E) :
    IntegrableOn (fun x => (1 - ‖x‖ ^ 2) • fderiv ℝ v x e) B μ := by
  simpa only [map_smul] using test_integrable μ hv
    (show Continuous (fun x : E => (1 - ‖x‖ ^ 2) • e) by fun_prop)

theorem field_integrable {v : E → E} {C : ℝ≥0} (hv : LipschitzWith C v) (e : E) :
    IntegrableOn (fun x => (2 * ⟪x,e⟫) • fderiv ℝ v x x -
        (1 - ‖x‖ ^ 2) • fderiv ℝ v x e) B μ := by
  simpa only [map_sub,map_smul] using test_integrable μ hv
    (show Continuous (fun x : E => (2 * ⟪x,e⟫) • x - (1 - ‖x‖ ^ 2) • e) by fun_prop)

end Elastic.RadialTest
