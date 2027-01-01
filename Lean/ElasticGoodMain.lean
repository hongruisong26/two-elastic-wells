import ElasticGoodApprox
import ElasticGoodTransfer

/-! Lipschitz truncation up to the separate Sobolev locality step. -/
open MeasureTheory Metric Module Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Elastic.Good

variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
  [NormedAddCommGroup W]

/-- The extension constant can be chosen before f and G. -/
theorem truncation_of_approx (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (V : Type*) [NormedAddCommGroup V] [NormedSpace ℝ V] [FiniteDimensional ℝ V]
    {K : Set W} (hc : IsCompact K) (hne : K.Nonempty) :
    ∃ L : ℝ≥0, ∀ (f : E → V) (G : E → W),
      IntegrableOn f (ball (0:E) 1) μ → IntegrableOn G (ball (0:E) 1) μ →
      SmoothApprox μ f G →
      ∃ (v : E → V) (S : Set E), MeasurableSet S ∧ LipschitzWith L v ∧
        EqOn f v (ball (0:E) 1 \ S) ∧
        (μ.restrict (ball (0:E) 1)).real S ≤
          4 ^ finrank ℝ E * ∫ z in ball (0:E) 1, infDist (G z) K ∂μ := by
  let _ := FiniteDimensional.completeSpace ℝ V
  obtain ⟨M, _, hM⟩ := compact_data (μ := μ) (V := V) hc hne
  refine ⟨lipschitzExtensionConstant V *
    bound (finrank ℝ E) (2 * 2 ^ finrank ℝ E) M, ?_⟩
  intro f G hf hG a
  exact (hM f G _ (by positivity) hf hG (a.poincare hf hG)).truncation
    (Eventually.of_forall fun _ => infDist_nonneg)

end Elastic.Good
