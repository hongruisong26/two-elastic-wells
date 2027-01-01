import ElasticDirectEnergy
import ElasticSeparation
import ElasticSobolevBall
open MeasureTheory Metric Set Elastic.Rank Elastic.Forward Elastic.Radial Elastic.Sobolev
open scoped ENNReal NNReal
noncomputable section
namespace Elastic.Verified

/-- Main theorem without a single-well hypothesis. The equivalences
and barycentric hull statement are defined in Elastic.Single.Criterion
(see ElasticFJM.lean). -/
theorem main {n : ℕ} (h2 : 2 ≤ n) : Elastic.Single.Criterion n := by
  have : NeZero n := ⟨by omega⟩
  intro A B ha hb hne p hp hn
  exact Elastic.Single.main_from_energy h2 (Elastic.Direct.rotation_energy volume) ha hb hne hp hn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
  {K : Set (E →L[ℝ] E)}
local notation "J" => Elastic.MetricLink.encode b

/-- The original W¹,¹ statement, with weak gradients and all translated
and rescaled balls. The small-fraction estimate holds on all subballs. -/
theorem lem4_prop5 (hk : SmallPhaseHypothesis K) :
    ∃ ε c T C : ℝ, 0 < ε ∧ 0 < c ∧ 0 < T ∧ 0 < C ∧
      ∀ (a : E) (r : ℝ), 0 < r → ∀ (f : E → E) (G : E → E →L[ℝ] E),
        SobolevOn 1 (ball a r) f G →
        (∀ (z : E) (s : ℝ), 0 < s → ball z s ⊆ ball a r →
          (⨍ x in ball z s, phase J K (G x)) ≤ ε →
          c * (⨍ x in ball z s, phase J K (G x)) ≤ (⨍ x in ball z s, error J K (G x))) ∧
        min (∫ x in ball a r, phase J K (G x)) (∫ x in ball a r, 1-phase J K (G x))
          ≤ C * (∫ x in ball a r, max (error J K (G x)-T) 0) := by
  have hs := (Elastic.Rigid.weak_iff_id volume _ (Elastic.MetricLink.dominates b)).mpr
    (Elastic.Single.single_well volume (Elastic.Direct.rotation_energy volume))
  obtain ⟨ε,c,he,hc,small⟩ := Elastic.BallEstimate.all_subballs volume b hk hs
  obtain ⟨T,C,ht,hC,tail⟩ := Elastic.BallEstimate.proposition_five volume b hk hs
  refine ⟨ε,c,T,C,he,hc,ht,hC,?_⟩
  intro a r hr f G hf
  have fi := memLp_one_iff_integrable.mp hf.1
  have gi := memLp_one_iff_integrable.mp hf.2.1
  have approx := Elastic.Density.of_sobolev hr le_rfl hf
  exact ⟨small a r f G fi gi approx,tail a r hr f G fi gi approx⟩

open Elastic.Example
theorem separating_witness :
    F ∈ polyHull W ∧ F ∉ W ∧
    ∀ p : ℝ≥0∞, 1 ≤ p → F.toEuclideanLin.toContinuousLinearMap ∉
      baryHull p (openCube 3) (wells 1 H) := by
  refine ⟨in_polyHull,outside,?_⟩
  intro p hp
  have eq := (main (by decide : 2 ≤ 3) Matrix.PosDef.one H_pos
    (Ne.symm H_ne_one) hp (by decide)).2.2.2 rankCondition
  rw [eq]
  intro ha
  exact outside (ha.imp matrix_mem matrix_mem)

end Elastic.Verified
end
