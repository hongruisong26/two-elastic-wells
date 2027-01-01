import ElasticHigher
import ElasticSupport

open MeasureTheory Metric Filter Topology Set Elastic.Sobolev Elastic.Young Elastic.Rank
open scoped ENNReal NNReal ZeroAtInfty
noncomputable section
namespace Elastic.Forward

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {ν : E → Measure (E →L[ℝ] E)} {G : ℕ → E → E →L[ℝ] E} {U : Set E}

variable [IsFiniteMeasure (volume.restrict U)]

theorem approach {p : ℝ≥0∞} (hp : 1 ≤ p) {f : ℕ → E → E}
    (h : SobolevSequence p U f G) (gen : FieldWeakStarTests U G ν)
    (prob : ∀ᵐ x ∂volume.restrict U, IsProbabilityMeasure (ν x))
    {W : Set (E →L[ℝ] E)} (hw : IsCompact W) (hn : W.Nonempty)
    (hs : ∀ᵐ x ∂volume.restrict U, lawSupport (ν x) ⊆ W) :
    Tendsto (fun j => ∫ x in U, infDist (G j x) W) atTop (𝓝 0) := by
  have ui : UniformIntegrable G 1 (volume.restrict U) := by
    rcases hp.eq_or_lt with he|hl
    · exact h.2.2 he.symm
    · exact uniform_of_higher hl (fun j => (h.1 j).2.1.aestronglyMeasurable) h.2.1
  have ig (j) : IntegrableOn (G j) U := memLp_one_iff_integrable.mp (ui.memLp j)
  have id (j) := Elastic.Bridge.distance_integrable (ig j) hn
  obtain ⟨A,hA⟩ := hn
  refine Elastic.Bridge.uncut _ id (fun _ => Eventually.of_forall fun _ => infDist_nonneg)
    (truncation_limit gen prob ig hw ⟨A,hA⟩ hs)
    (Elastic.Bridge.uniform_tail G _ id (norm_nonneg A) ?_ ui)
  intro j
  filter_upwards with x
  exact (infDist_le_dist_of_mem hA).trans (by rw [dist_eq_norm]; exact norm_sub_le ..)

end Elastic.Forward
end
