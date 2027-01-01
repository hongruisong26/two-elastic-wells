import ElasticKornSquare
import ElasticCov
import ElasticUniform

open MeasureTheory Metric Filter Set Module Elastic.Rank Elastic.Good Elastic.Radial Elastic.Analysis
open scoped RealInnerProductSpace Topology ENNReal NNReal
noncomputable section
namespace Elastic.Korn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]

local notation "B" => ball (0:E) 1
local notation "J" => ContinuousLinearMap.id ℝ (E →L[ℝ] E)

local notation "m" => μ.real (ball (0:E) 1)
local notation "U" => μ.restrict (ball (0:E) 1)

omit [BorelSpace E] in
theorem mass (μ : Measure E) [Measure.IsAddHaarMeasure μ] :
    0 < μ.real (ball (0:E) 1) :=
  ENNReal.toReal_pos (measure_ball_pos μ _ zero_lt_one).ne' measure_ball_lt_top.ne

theorem ci {Y : Type*} [NormedAddCommGroup Y] {f : E → Y} (h : Continuous f) :
    Integrable f U :=
  (h.continuousOn.integrableOn_compact (isCompact_closedBall (0:E) 1)).mono_set
    ball_subset_closedBall

theorem centred_pairs {v : E → E} (hv : Continuous v) (hz : (∫ x in B, v x ∂μ) = 0) :
    m * (∫ x in B, ‖v x‖ ^ 2 ∂μ) ≤ ∫ z : E × E, ‖v z.2 - v z.1‖ ^ 2 ∂(U).prod U := by
  let _ : IsFiniteMeasure U := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have ip : Integrable (fun z : E × E => ‖v z.2 - v z.1‖ ^ 2) ((U).prod U) := by
    rw [Measure.prod_restrict]
    apply IntegrableOn.mono_set _ (Set.prod_mono ball_subset_closedBall ball_subset_closedBall)
    exact (((hv.comp continuous_snd).sub (hv.comp continuous_fst)).norm.pow 2).continuousOn.integrableOn_compact
      ((isCompact_closedBall (0:E) 1).prod (isCompact_closedBall (0:E) 1))
  rw [integral_prod _ ip,← integral_const_mul]
  apply integral_mono ((ci (hv.norm.pow 2)).const_mul _) ip.integral_prod_left
  intro x
  have i : Integrable (fun y => ‖v y - v x‖ ^ 2) U :=
    ci ((hv.sub continuous_const).norm.pow _)
  let l := innerSL ℝ (v x)
  have il : Integrable (fun y => l (v y)) U := l.integrable_comp (ci hv)
  have h : m * ‖v x‖ ^ 2 ≤ ∫ y in B, ‖v y - v x‖ ^ 2 + 2*l (v y) ∂μ := by
    rw [← smul_eq_mul,← setIntegral_const]
    apply integral_mono (integrable_const _) (i.add (il.const_mul 2))
    intro y
    change ‖v x‖ ^ 2 ≤ ‖v y - v x‖ ^ 2 + 2*⟪v x,v y⟫
    rw [norm_sub_sq_real,real_inner_comm (v x)]
    linarith [sq_nonneg ‖v y‖]
  rw [integral_add i (il.const_mul 2), integral_const_mul,
    ContinuousLinearMap.integral_comp_comm l (ci hv),hz,map_zero,mul_zero,add_zero] at h
  exact h

end Elastic.Korn
