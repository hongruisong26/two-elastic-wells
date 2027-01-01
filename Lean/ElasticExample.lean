import ElasticExampleSpectrum
import ElasticExampleHull

/-! Eight real matrices in the union of two rank-separated wells. All
affine identities of minors hold at a barycentre outside those wells.
The lifted hull is defined using the usual order-two cofactor signs. -/
noncomputable section
namespace Elastic.Example
open Matrix Elastic.Rank

theorem entries (i j : Fin 3) :
    ∑ k : Index, weight k * atom k i j = F i j := by
  have h := congrArg (fun M : Mat => M i j) avg_first
  simpa only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul] using h

/-- The determinant of each of the nine two-by-two submatrices, specified
by the deleted row and column. Both cofactor signs are cancelled. -/
theorem second_minor (i j : Fin 3) :
    (∑ k : Index, weight k * ((atom k).submatrix i.succAbove j.succAbove).det) =
      (F.submatrix i.succAbove j.succAbove).det := by
  have h := congrArg (fun M : Mat => M j i) avg_second
  simp only [Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul,
    adjugate_fin_succ_eq_det_submatrix] at h
  let c := (-1:ℝ) ^ (i.val + j.val)
  have hc : c ≠ 0 := pow_ne_zero _ (by norm_num)
  apply mul_left_cancel₀ hc
  rw [Finset.mul_sum]
  refine Eq.trans (Finset.sum_congr rfl (fun k _ => mul_left_comm c (weight k) _)) ?_
  exact h

/-- One witness to the strict separation of the two-well set and its
polyconvex hull, together with the full cross-well rank condition. -/
theorem counterexample :
    (1 : Mat).PosDef ∧ H.PosDef ∧ (1 : Mat) ≠ H ∧
    (∀ R S : Mat, ProperMatrix R → ProperMatrix S → 1 < (R * (1 : Mat) - S * H).rank) ∧
    (Set.range atom).ncard = 8 ∧
    (∀ k : Index, 0 < weight k ∧ atom k ∈ W ∧ (atom k).det = 1) ∧
    (∑ k : Index, weight k) = 1 ∧
    (∀ j : Fin 2, ∑ i : Fin 4, weight (i,j) = 1/2) ∧
    (∑ k : Index, weight k • atom k) = F ∧
    (∑ k : Index, weight k • (atom k).adjugateᵀ) = F.adjugateᵀ ∧
    (∑ k : Index, weight k * (atom k).det) = F.det ∧
    F ∈ polyHull W ∧ F ∉ W :=
  ⟨Matrix.PosDef.one, H_pos, Ne.symm H_ne_one, rankCondition, eight_atoms,
    fun k => ⟨positive k, atom_mem k, atom_det k⟩, normed, mass_each,
    avg_first, avg_cofactor, avg_third, in_polyHull, outside⟩

end Elastic.Example
