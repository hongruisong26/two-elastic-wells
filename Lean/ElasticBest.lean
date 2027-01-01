import ElasticCriterion
import ElasticCov
import ElasticVariation

open MeasureTheory Metric Filter Set Module Elastic.Rank Elastic.Radial
open scoped RealInnerProductSpace Topology ENNReal NNReal
noncomputable section
namespace Elastic.Single
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]
local notation "B" => ball (0:E) 1
local notation "Iop" => ContinuousLinearMap.id ℝ (E →L[ℝ] E)

private theorem two_squares {Y : Type*} [NormedAddCommGroup Y] (u v w : Y) :
    ‖u-v‖^2 ≤ 2*‖u-w‖^2 + 2*‖v-w‖^2 := by
  have h := dist_triangle u w v
  rw [dist_eq_norm,dist_eq_norm,dist_eq_norm,norm_sub_rev w v] at h
  exact (pow_le_pow_left₀ (norm_nonneg _) h 2).trans
    (by nlinarith [sq_nonneg (‖u-w‖-‖v-w‖)])

variable {C : ℝ≥0} {v : E → E}

omit [Nontrivial E] in
theorem translate (hv : LipschitzWith C v) : ∃ d : E,
    LipschitzWith C (fun x => v x - d) ∧ (∫ x in B, v x - d ∂μ) = 0 := by
  have hp : 0 < μ.real B :=
    ENNReal.toReal_pos (measure_ball_pos _ _ (by positivity)).ne' measure_ball_lt_top.ne
  let d := (μ.real B)⁻¹ • ∫ x in B, v x ∂μ
  refine ⟨d,?_,?_⟩
  · apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,sub_sub_sub_cancel_right,← dist_eq_norm]
    exact hv.dist_le_mul x y
  · have hi : IntegrableOn v B μ :=
      (hv.continuous.continuousOn.integrableOn_compact (isCompact_closedBall (0:E) 1)).mono_set
        ball_subset_closedBall
    rw [integral_sub hi (integrableOn_const measure_ball_lt_top.ne),setIntegral_const]
    simp only [d,smul_inv_smul₀ hp.ne',sub_self]

omit [Nontrivial E] in
theorem best_matrix (hv : LipschitzWith C v)
    (Q R : E →L[ℝ] E) (h : (∫ x in B, ‖Q x-v x‖^2 ∂μ) ≤ ∫ x in B, ‖R x-v x‖^2 ∂μ) :
    (∫ x in B, ‖(Q - R) x‖^2 ∂μ) ≤ 4 * (∫ x in B, ‖R x-v x‖^2 ∂μ) := by
  have hi : IntegrableOn (fun x => ‖(Q - R) x‖^2) B μ :=
    (((Q - R).continuous.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0:E) 1)).mono_set ball_subset_closedBall
  have iq := (energy_disp_integrable μ hv Q).const_mul (2:ℝ)
  have ir := (energy_disp_integrable μ hv R).const_mul (2:ℝ)
  have h₁ : (∫ x in B, ‖(Q - R) x‖^2 ∂μ) ≤
      ∫ x in B, 2*‖Q x-v x‖^2 + 2*‖R x-v x‖^2 ∂μ :=
    integral_mono hi (iq.add ir) (fun x => two_squares (Q x) (R x) (v x))
  rw [integral_add iq ir,integral_const_mul,integral_const_mul] at h₁
  linarith only [h,h₁]

omit [Nontrivial E] in
theorem gradient_compare (hv : LipschitzWith C v) (Q R : E →L[ℝ] E) :
    (∫ x in B, ‖Q - fderiv ℝ v x‖^2 ∂μ) ≤
      μ.real B * (2*‖Q-R‖^2) + 2*(∫ x in B, ‖R - fderiv ℝ v x‖^2 ∂μ) := by
  have hi : IntegrableOn (fun _ => 2*‖Q-R‖^2) B μ := integrableOn_const measure_ball_lt_top.ne
  have ir := (energy_grad_integrable μ hv R).const_mul (2:ℝ)
  rw [← smul_eq_mul,← setIntegral_const,← integral_const_mul,← integral_add hi ir]
  apply integral_mono (energy_grad_integrable μ hv Q) (hi.add ir)
  intro x
  simpa only [norm_sub_rev (fderiv ℝ v x) R] using! two_squares Q (fderiv ℝ v x) R

theorem transfer {P : ℝ} (hp : 0 < P) :
    ∃ T : ℝ, 0 < T ∧ ∀ (C : ℝ≥0) (v : E → E), LipschitzWith C v →
      ∀ Q R : E →L[ℝ] E,
      (∫ x in B, ‖Q x-v x‖^2 ∂μ) ≤ (∫ x in B, ‖R x-v x‖^2 ∂μ) →
      (∫ x in B, ‖R x-v x‖^2 ∂μ) ≤ P * (∫ x in B, ‖R - fderiv ℝ v x‖^2 ∂μ) →
      (∫ x in B, ‖Q - fderiv ℝ v x‖^2 ∂μ) ≤ T*(∫ x in B, ‖R - fderiv ℝ v x‖^2 ∂μ) := by
  obtain ⟨c,hc,h⟩ := Elastic.Covariance.lower μ
  have h0 : 0 ≤ μ.real B := measureReal_nonneg
  refine ⟨2+μ.real B * 2 * (4*P/c),by positivity,?_⟩
  intro C v hv Q R best hi
  have hh : ‖Q-R‖^2 ≤ 4*P/c * (∫ x in B, ‖R - fderiv ℝ v x‖^2 ∂μ) := by
    rw [div_mul_eq_mul_div,le_div_iff₀ hc]
    linarith only [h (Q-R),best_matrix μ hv Q R best,hi]
  apply (gradient_compare μ hv Q R).trans
  linarith only [mul_le_mul_of_nonneg_left hh h0]

end Elastic.Single
end
