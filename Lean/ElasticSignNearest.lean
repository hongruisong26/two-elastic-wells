import ElasticSign
import Mathlib.Topology.MetricSpace.HausdorffDistance

open Metric Elastic.Rank
open scoped RealInnerProductSpace
noncomputable section
namespace Elastic.Sign

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K : Set (E →L[ℝ] E)} {e f : E} {Q F : E →L[ℝ] E} {τ L M : ℝ}

/-- Tie goes to the contracting phase. -/
def label (K : Set (E →L[ℝ] E)) (F : E →L[ℝ] E) : ℝ :=
  if infDist F K ≤ infDist F (SO E) then 1 else 0

/-- Ambient operator-norm distance to the union. -/
def defect (K : Set (E →L[ℝ] E)) (F : E →L[ℝ] E) : ℝ :=
  infDist F (SO E ∪ K)

theorem SO_nonempty : (SO E).Nonempty := by
  refine ⟨ContinuousLinearMap.id ℝ E, ?_, fun _ => rfl⟩
  change LinearMap.det (LinearMap.id : E →ₗ[ℝ] E) = 1
  simp

variable [FiniteDimensional ℝ E]

/-- A nearest point in the assigned phase is also nearest to the union.
    Only a pointwise choice is made. No measurable selection is needed. -/
theorem nearest (hne : K.Nonempty) (hc : IsCompact K) (F : E →L[ℝ] E) :
    ∃ A, ((A ∈ SO E ∧ label K F = 0) ∨ (A ∈ K ∧ label K F = 1)) ∧
      ‖F-A‖ = defect K F := by
  have hU : (SO E ∪ K).Nonempty := hne.mono Set.subset_union_right
  by_cases h : infDist F K ≤ infDist F (SO E)
  · obtain ⟨A,hA,hD⟩ := hc.exists_infDist_eq_dist hne F
    refine ⟨A,Or.inr ⟨hA,by simp [label,h]⟩,?_⟩
    rw [← dist_eq_norm, ← hD, defect]
    apply le_antisymm _ (infDist_le_infDist_of_subset Set.subset_union_right hne)
    apply (le_infDist hU).mpr
    intro B hB
    rcases hB with hB | hB
    · exact h.trans (infDist_le_dist_of_mem hB)
    · exact infDist_le_dist_of_mem hB
  · obtain ⟨A,hA,hD⟩ := compact_SO.exists_infDist_eq_dist SO_nonempty F
    refine ⟨A,Or.inl ⟨hA,by simp [label,h]⟩,?_⟩
    rw [← dist_eq_norm, ← hD, defect]
    apply le_antisymm _ (infDist_le_infDist_of_subset Set.subset_union_left SO_nonempty)
    apply (le_infDist hU).mpr
    intro B hB
    rcases hB with hB | hB
    · exact infDist_le_dist_of_mem hB
    · exact (le_of_not_ge h).trans (infDist_le_dist_of_mem hB)

/-- The same loss constant M works for both projected inequalities and
    all frames. L bounds K and the current gradient, and dominates one. -/
theorem nearest_bounds (hne : K.Nonempty) (hc : IsCompact K)
    (hg : Elastic.Frame.Good K τ (e,f)) (ht : 0 < τ)
    (hq : Q ∈ SO E) (hf : ‖F‖ ≤ L)
    (hK : ∀ A ∈ K, ‖A‖ ≤ L) (hL : 1 ≤ L) (hM : 4 * (1+L) ≤ M) (x y : ℝ) :
    τ ^ 2 * label K F - M * defect K F ≤
      (1 - ⟪Q e,F e⟫) * (1 - ⟪Q f,F f⟫) - (-⟪Q e,F f⟫) * (-⟪Q f,F e⟫) ∧
    (x ^ 2 + y ^ 2) * (τ ^ 2 * label K F - M * defect K F) ≤
      x ^ 2 * (1 - ⟪Q f,F f⟫) + y ^ 2 * (1 - ⟪Q e,F e⟫) -
        x * y * ((-⟪Q e,F f⟫) + (-⟪Q f,F e⟫)) := by
  obtain ⟨A,phase,hd⟩ := nearest hne hc F
  have ha : ‖A‖ ≤ L := by
    rcases phase with ⟨hA,_⟩ | ⟨hA,_⟩
    · refine le_trans (A.opNorm_le_bound zero_le_one ?_) hL
      intro z
      rw [hA.2, one_mul]
    · exact hK A hA
  exact bounds_mono hg ht (gap_le_one hg hne) hq phase hd.le hf ha hM x y
end Elastic.Sign
