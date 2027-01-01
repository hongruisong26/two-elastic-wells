import ElasticApproxOn
import ElasticSobolevWeak
import ElasticRankDensity
import Mathlib.Analysis.Calculus.ContDiff.Convolution
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Haar.Unique

/-! Smooth probability kernels and their convolution operators. -/
noncomputable section
namespace Elastic.Density
open MeasureTheory Metric Module Filter Set ContinuousLinearMap
open scoped Topology ENNReal NNReal ContDiff Convolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- The radius is an external index. Thus shrinking the kernels never
requires a common compact support or a common bound on their height. -/
structure Kernel (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] (s : ℝ) where
  φ : E → ℝ
  smooth : ContDiff ℝ ∞ φ
  pos : ∀ x, 0 ≤ φ x
  supp : Function.support φ ⊆ ball (0:E) s
  mass : (∫ x, φ x) = 1

namespace Kernel
variable {s : ℝ}

def choose (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    {s : ℝ} (hs : 0 < s) : Kernel E s := by
  let b : ContDiffBump (0:E) := ⟨s/2, s, by positivity, by linarith⟩
  have ib : Integrable (fun x => b x) :=
    b.continuous.integrable_of_hasCompactSupport b.hasCompactSupport
  have hp : 0 < ∫ x, b x := by
    apply (integral_pos_iff_support_of_nonneg b.nonneg' ib).mpr
    rw [b.support_eq]
    exact measure_ball_pos volume 0 b.rOut_pos
  refine ⟨fun x => b x / ∫ y, b y, b.contDiff.div_const _,
    fun x => div_nonneg (b.nonneg' x) hp.le, ?_, ?_⟩
  · intro x hx
    have h : x ∈ Function.support (fun y => b y) := by
      intro he
      exact hx (by simp [he])
    rw [b.support_eq] at h
    exact h
  · rw [integral_div, div_self hp.ne']

theorem closed_support (b : Kernel E s) :
    tsupport b.φ ⊆ closedBall (0:E) s :=
  closure_minimal (b.supp.trans ball_subset_closedBall) isClosed_closedBall

theorem compact (b : Kernel E s) : HasCompactSupport b.φ :=
  (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) b.closed_support

theorem integ (b : Kernel E s) : Integrable b.φ :=
  b.smooth.continuous.integrable_of_hasCompactSupport b.compact

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

def op (b : Kernel E s) (h : E → Y) : E → Y :=
  b.φ ⋆[lsmul ℝ ℝ, volume] h

theorem op_continuous (b : Kernel E s) {h : E → Y} (ih : Integrable h) :
    Continuous (b.op h) :=
  b.compact.continuous_convolution_left (lsmul ℝ ℝ) b.smooth.continuous ih.locallyIntegrable

theorem op_integrable (b : Kernel E s) {h : E → Y} (ih : Integrable h) :
    Integrable (b.op h) :=
  b.integ.integrable_convolution (lsmul ℝ ℝ) ih

theorem exists_at (b : Kernel E s) {h : E → Y} (ih : Integrable h) (x : E) :
    ConvolutionExistsAt b.φ h x (lsmul ℝ ℝ) volume :=
  b.compact.convolutionExists_left (lsmul ℝ ℝ) b.smooth.continuous ih.locallyIntegrable x

end Kernel
end Elastic.Density
