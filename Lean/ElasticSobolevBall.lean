import ElasticMain
open MeasureTheory Metric Set Elastic.Rank Elastic.Forward Elastic.Radial Elastic.Sobolev
open scoped ENNReal NNReal
noncomputable section
namespace Elastic.Single
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
  {K : Set (E →L[ℝ] E)}
local notation "J" => Elastic.MetricLink.encode b

/-- The original W¹,¹ statement, with weak gradients and all translated
and rescaled balls. The small-fraction estimate holds on all subballs. -/
theorem lem4_prop5 (h : FJM b) (hk : SmallPhaseHypothesis K) :
    ∃ ε c T C : ℝ, 0 < ε ∧ 0 < c ∧ 0 < T ∧ 0 < C ∧
      ∀ (a : E) (r : ℝ), 0 < r → ∀ (f : E → E) (G : E → E →L[ℝ] E),
        SobolevOn 1 (ball a r) f G →
        (∀ (z : E) (s : ℝ), 0 < s → ball z s ⊆ ball a r →
          (⨍ x in ball z s, phase J K (G x)) ≤ ε →
          c * (⨍ x in ball z s, phase J K (G x)) ≤ (⨍ x in ball z s, error J K (G x))) ∧
        min (∫ x in ball a r, phase J K (G x)) (∫ x in ball a r, 1-phase J K (G x))
          ≤ C * (∫ x in ball a r, max (error J K (G x)-T) 0) := by
  obtain ⟨⟨ε,c,he,hc,small⟩,⟨T,C,ht,hC,tail⟩⟩ := sobolev_ball b h hk
  refine ⟨ε,c,T,C,he,hc,ht,hC,?_⟩
  intro a r hr f G hf
  have fi := memLp_one_iff_integrable.mp hf.1
  have gi := memLp_one_iff_integrable.mp hf.2.1
  have approx := Elastic.Density.of_sobolev hr le_rfl hf
  exact ⟨small a r f G fi gi approx,tail a r hr f G fi gi approx⟩

end Elastic.Single
end
