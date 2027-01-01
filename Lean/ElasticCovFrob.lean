import ElasticCovExact
import ElasticFrob
import Mathlib.MeasureTheory.Integral.Average

/-! The Frobenius version of the linear second moment used in Lemma 3. -/
noncomputable section
namespace Elastic.Covariance
open MeasureTheory Measure Filter Set Metric Module Elastic.MetricLink
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]
local notation "B" => ball (0:E) 1
local notation "nE" => finrank ℝ E

set_option maxHeartbeats 650000 in
theorem linear_second {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (A : E →L[ℝ] E) :
    (∫ x in B, ‖A x‖ ^ 2 ∂μ) = (μ.real B / (nE+2)) * ‖encode b A‖ ^ 2 := by
  let T := ContinuousLinearMap.adjoint A
  have hi (i : ι) : IntegrableOn (fun x => ⟪x,T (b i)⟫ ^ 2) B μ :=
    (((continuous_id.inner continuous_const).pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0:E) 1)).mono_set ball_subset_closedBall
  have he (i : ι) : (∫ x in B, ⟪x,T (b i)⟫ ^ 2 ∂μ) =
      (μ.real B / (nE+2)) * ‖T (b i)‖ ^ 2 := by
    simpa only [real_inner_self_eq_norm_sq, pow_two] using
      exact_isotropy μ (T (b i)) (T (b i))
  calc
    _ = ∫ x in B, ∑ i, ⟪x,T (b i)⟫ ^ 2 ∂μ := by
      simp only [T,ContinuousLinearMap.adjoint_inner_right,b.sum_sq_inner_left]
    _ = _ := by
      rw [integral_finsetSum _ (fun i _ => hi i)]
      simp only [he,← Finset.mul_sum,← norm_sq,T,norm_adjoint]

theorem average_linear_second {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (A : E →L[ℝ] E) :
    (⨍ x in B, ‖A x‖ ^ 2 ∂μ) = ‖encode b A‖ ^ 2 / (nE+2) := by
  have hp : 0 < μ.real B :=
    ENNReal.toReal_pos (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne
  rw [setAverage_eq,smul_eq_mul,linear_second μ b A]
  field_simp

theorem average_rotations {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (R Q : E →L[ℝ] E) :
    (⨍ x in B, ‖R x - Q x‖ ^ 2 ∂μ) = ‖encode b (R-Q)‖ ^ 2 / (nE+2) :=
  average_linear_second μ b (R-Q)

end Elastic.Covariance
