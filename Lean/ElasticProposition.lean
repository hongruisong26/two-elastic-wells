import ElasticTail
import ElasticRescale
import ElasticEnergyFrob

open MeasureTheory Metric Set Elastic.Rank Elastic.Good Elastic.Radial
noncomputable section
namespace Elastic.BallEstimate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]
  {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
  {K : Set (E →L[ℝ] E)}
local notation "J" => Elastic.MetricLink.encode b

theorem all_subballs (hk : SmallPhaseHypothesis K) (hs : WeakSingleWell μ J) :
    OnSubballs μ b K := by
  obtain ⟨ε,c,he,hc,h⟩ := unit μ b hk hs
  refine ⟨ε,c,he,hc,?_⟩
  rintro a R f G hf hg ⟨app⟩ z r hr sub
  obtain ⟨if',ig',ha'⟩ := app.rescale isBounded_ball hf hg z hr sub
  rw [← Elastic.Similarity.scale_average μ z hr (fun x => phase J K (G x)),
      ← Elastic.Similarity.scale_average μ z hr (fun x => error J K (G x))]
  exact h _ _ if' ig' ha'

/-- Proposition 5 for integrable, strongly approximable gradients; the
two quantitative single-well bounds are the remaining analytic input. -/
theorem proposition_five (hk : SmallPhaseHypothesis K) (hs : WeakSingleWell μ J) :
    TailEstimate μ b K :=
  tail_of_subballs μ b (all_subballs μ b hk hs)

open scoped NNReal
local notation "B" => ball (0:E) 1

/-- A single entry point for Lemma 4 and Proposition 5, showing explicitly
the two estimates used from Lemma 3. No hypotheses on truncations, tilted
frames, fluxes, or smaller balls are required. -/
theorem from_quadratics (hk : SmallPhaseHypothesis K)
    (h : ∀ C : ℝ≥0, ∃ P γ : ℝ, 0 < P ∧ 0 < γ ∧
      ∀ v : E → E, LipschitzWith C v →
        ∃ (d : E) (Q : E →L[ℝ] E), Q ∈ SO E ∧
          (∫ x in B, ‖Q x - (v x - d)‖ ^ 2 ∂μ) ≤
            P * (∫ x in B, infDist (J (fderiv ℝ v x)) (J '' SO E) ∂μ) ^ (1+2*γ) ∧
          (∫ x in B, ‖J (Q - fderiv ℝ v x)‖ ^ 2 ∂μ) ≤
            P * (∫ x in B, infDist (J (fderiv ℝ v x)) (J '' SO E) ∂μ)) :
    OnSubballs μ b K ∧ TailEstimate μ b K := by
  have hs := weak_of_translated_quadratics μ J (Elastic.MetricLink.dominates b) h
  exact ⟨all_subballs μ b hk hs,proposition_five μ b hk hs⟩

end Elastic.BallEstimate
end
