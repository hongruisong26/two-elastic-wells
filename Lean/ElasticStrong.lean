import ElasticGoodMain
import Mathlib.Analysis.InnerProductSpace.Basic

/-! Strong approximation by maps and their actual Fréchet derivatives. -/
open MeasureTheory Metric Module Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Elastic.Good

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]

structure StrongApprox (μ : Measure E) (f : E → E) (G : E → E →L[ℝ] E) where
  k : ℕ → E → E
  D : ℕ → E → E →L[ℝ] E
  ck : ∀ j, Continuous (k j)
  cD : ∀ j, Continuous (D j)
  hd : ∀ j, ∀ x ∈ ball (0:E) 1, HasFDerivAt (k j) (D j x) x
  tk : Tendsto (fun j => ∫ x in ball (0:E) 1, ‖f x - k j x‖ ∂μ) atTop (𝓝 0)
  tD : Tendsto (fun j => ∫ x in ball (0:E) 1, ‖G x - D j x‖ ∂μ) atTop (𝓝 0)

end Elastic.Good
