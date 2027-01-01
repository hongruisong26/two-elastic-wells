import ElasticKornPairs
import ElasticCovPoincare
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

theorem poincare {v : E → E} {C : ℝ≥0} (hv : LipschitzWith C v)
    (hz : (∫ x in B, v x ∂μ) = 0) (R : E →L[ℝ] E) :
    (∫ x in B, ‖R x - v x‖ ^ 2 ∂μ) ≤
      (4 * 2 ^ finrank ℝ E) * ∫ x in B, ‖R - fderiv ℝ v x‖ ^ 2 ∂μ := by
  have h0 : (∫ x in B, R x - v x ∂μ) = 0 := by
    rw [integral_sub (ci R.continuous) (ci hv.continuous),hz,sub_zero]
    change (∫ x in B, R (id x) ∂μ) = 0
    rw [ContinuousLinearMap.integral_comp_comm R (ci continuous_id)]
    exact (congrArg R (Elastic.Covariance.center μ)).trans (map_zero R)
  apply (mul_le_mul_iff_right₀ (mass μ)).mp
  exact ((centred_pairs (R.continuous.sub hv.continuous) h0).trans
    (Elastic.Covariance.pair_poincare μ hv R)).trans_eq (by ring)

end Elastic.Korn