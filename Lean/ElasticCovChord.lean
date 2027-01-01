import ElasticEnergy
import ElasticLine
import Mathlib.Analysis.InnerProductSpace.Adjoint

/-! The projected chord bound for arbitrary rotations on the unit ball. -/
noncomputable section
namespace Elastic.Covariance
open MeasureTheory Measure Filter Set Metric Module Elastic.Rank Elastic.Radial
open scoped ENNReal NNReal Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]
local notation "B" => ball (0:E) 1
variable {C : ℝ≥0} {v : E → E} {Q : E →L[ℝ] E}

/- The derivative of the rotated displacement in an arbitrary direction,
obtained from the unit-direction estimate. -/
omit [MeasurableSpace E] [BorelSpace E] in
theorem directional {F : E →L[ℝ] E} (hQ : Q ∈ SO E) (hF : ‖F‖ ≤ C) (w : E) :
    |⟪Q w, (Q-F) w⟫| ≤
      ‖w‖ ^ 2 * (‖Q-F‖ ^ 2 + ((C:ℝ)+1) * infDist F (SO E)) := by
  by_cases hw : w = 0
  · simp [hw]
  let e := ‖w‖⁻¹ • w
  have he : ‖e‖ = 1 := by
    unfold e
    rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    exact inv_mul_cancel₀ (norm_ne_zero_iff.mpr hw)
  have hd := diagonal_bound (ContinuousLinearMap.id ℝ (E →L[ℝ] E))
    (fun _ => le_rfl) hQ hF he
  have hr : rotError (ContinuousLinearMap.id ℝ (E →L[ℝ] E)) F = infDist F (SO E) := by
    unfold rotError
    change infDist F (id '' SO E) = _
    rw [Set.image_id]
  rw [hr] at hd
  have hbase : |⟪Q e, (Q-F) e⟫| ≤ ‖Q-F‖ ^ 2 + ((C:ℝ)+1) * infDist F (SO E) := by
    rw [_root_.sub_apply,inner_sub_right,real_inner_self_eq_norm_sq,hQ.2,he,one_pow]
    exact (le_mul_of_one_le_left (abs_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans hd
  have hs : ‖w‖ • e = w := smul_inv_smul₀ (norm_ne_zero_iff.mpr hw) w
  have hmul : |⟪Q w, (Q-F) w⟫| = ‖w‖ ^ 2 * |⟪Q e, (Q-F) e⟫| := by
    calc
      _ = |⟪Q (‖w‖ • e), (Q-F) (‖w‖ • e)⟫| := by rw [hs]
      _ = _ := by
        rw [map_smul Q ‖w‖ e,map_smul (Q-F) ‖w‖ e,real_inner_smul_left,real_inner_smul_right,
          ← mul_assoc,← sq,abs_mul,abs_of_nonneg (sq_nonneg _)]
  rw [hmul]
  exact mul_le_mul_of_nonneg_left hbase (sq_nonneg _)

set_option maxHeartbeats 800000 in
theorem chord (hv : LipschitzWith C v) (hQ : Q ∈ SO E) :
    (∫ z : E × E, |⟪Q (z.2 - z.1), (Q z.2 - v z.2) - (Q z.1 - v z.1)⟫|
      ∂(μ.restrict B).prod (μ.restrict B)) ≤
      4 * (μ.real B * (2 ^ finrank ℝ E *
        ((∫ x in B, ‖Q - fderiv ℝ v x‖ ^ 2 ∂μ) +
         ((C:ℝ)+1) * (∫ x in B, infDist (fderiv ℝ v x) (SO E) ∂μ)))) := by
  let F := fderiv ℝ v
  let b := fun x => ‖Q - F x‖ ^ 2 + ((C:ℝ)+1) * infDist (F x) (SO E)
  let f := (B).indicator b
  let U := fun x => ContinuousLinearMap.adjoint Q (Q x - v x)
  let N := toMeasurable μ {x | ¬ DifferentiableAt ℝ v x}
  have hm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN : μ N = 0 := by
    unfold N
    rw [measure_toMeasurable]
    exact ae_iff.mp hv.ae_differentiableAt
  have hd (x : E) (hx : x ∈ B) (hn : x ∉ N) :
      ∃ D : E →L[ℝ] E, HasFDerivAt U D x ∧ ∀ w, |⟪w, D w⟫| ≤ ‖w‖ ^ 2 * f x := by
    have hx' : DifferentiableAt ℝ v x := by
      by_contra h
      exact hn (subset_toMeasurable μ _ h)
    refine ⟨(ContinuousLinearMap.adjoint Q).comp (Q - F x),
      (ContinuousLinearMap.adjoint Q).hasFDerivAt.comp x
        (Q.hasFDerivAt.sub hx'.hasFDerivAt),?_⟩
    intro w
    rw [ContinuousLinearMap.comp_apply,ContinuousLinearMap.adjoint_inner_right,
      show f x = b x from indicator_of_mem hx b]
    exact directional hQ (norm_fderiv_le_of_lipschitz ℝ hv) w
  have mf : Measurable f := by
    have hme : Measurable F := measurable_fderiv ℝ v
    exact (((measurable_const.sub hme).norm.pow_const 2).add
      (measurable_const.mul ((continuous_infDist_pt (SO E)).measurable.comp hme))).indicator
        measurableSet_ball
  have : IsFiniteMeasure (μ.restrict B) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have igr := energy_grad_integrable μ hv Q
  have iro : IntegrableOn (fun x => infDist (F x) (SO E)) B μ :=
    Elastic.Bridge.distance_integrable (derivative_integrable hv) Elastic.Sign.SO_nonempty
  have hi : Integrable f μ :=
    (integrable_indicator_iff measurableSet_ball).mpr (igr.add (iro.const_mul _))
  have hn (x : E) : 0 ≤ f x := by
    by_cases hx : x ∈ B
    · rw [show f x = b x from indicator_of_mem hx b]
      exact add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) infDist_nonneg)
    · exact (indicator_of_notMem hx b).symm.le
  have hb (x : E) :
      ‖f x‖ ≤ (‖Q‖ + (C:ℝ)) ^ 2 + ((C:ℝ)+1) * (‖Q‖ + (C:ℝ)) := by
    have hg : ‖F x‖ ≤ C := norm_fderiv_le_of_lipschitz ℝ hv
    have hl : ‖Q-F x‖ ≤ ‖Q‖+(C:ℝ) := (norm_sub_le _ _).trans (add_le_add le_rfl hg)
    have he : infDist (F x) (SO E) ≤ ‖Q‖+(C:ℝ) :=
      (infDist_le_dist_of_mem hQ).trans (by rw [dist_comm,dist_eq_norm]; exact hl)
    rw [Real.norm_of_nonneg (hn x)]
    by_cases hx : x ∈ B
    · rw [show f x = b x from indicator_of_mem hx b]
      exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) hl 2)
        (mul_le_mul_of_nonneg_left he (by positivity))
    · rw [show f x = 0 from indicator_of_notMem hx b]
      positivity
  have hL := (ContinuousLinearMap.adjoint Q).lipschitzWith.comp (Q.lipschitzWith.sub hv)
  have ht := Elastic.Analysis.projected_difference hL.lipschitzOnWith hm hN hd mf hi hn hb
  have he : (∫ x, f x ∂μ) = (∫ x in B, ‖Q - fderiv ℝ v x‖ ^ 2 ∂μ) +
      ((C:ℝ)+1) * (∫ x in B, infDist (fderiv ℝ v x) (SO E) ∂μ) := by
    unfold f b F
    rw [integral_indicator measurableSet_ball,integral_add igr (iro.const_mul _),
      integral_const_mul]
  rw [he] at ht
  refine le_trans (le_of_eq (integral_congr_ae ?_)) ht
  filter_upwards with z
  simp only [Function.comp_apply,← map_sub,ContinuousLinearMap.adjoint_inner_right]

end Elastic.Covariance
