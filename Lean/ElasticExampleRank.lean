import ElasticExampleData

/-! Exact value of the middle singular value by two plane intersections.
This also verifies the rank condition for arbitrary proper rotations. -/
noncomputable section
namespace Elastic.Example
open Matrix Module Submodule Elastic.Rank
local notation "V" => EuclideanSpace ℝ (Fin 3)

private theorem plane_witness (P : Submodule ℝ V) (hp : finrank ℝ P = 2) :
    ∃ x ∈ P, 0 < ‖x‖ ∧ ‖H.toEuclideanLin x‖ = (1/9:ℝ) * ‖x‖ := by
  let L : V →ₗ[ℝ] ℝ := (EuclideanSpace.proj (0 : Fin 3)).toLinearMap
  have hr : finrank ℝ L.range ≤ 1 := by simpa using L.range.finrank_le
  have hk : P ⊓ L.ker ≠ ⊥ := by
    intro hz
    have hh := P.finrank_sup_add_finrank_inf_eq L.ker
    rw [hz, finrank_bot] at hh
    have hd := L.finrank_range_add_finrank_ker
    have hs := (P ⊔ L.ker).finrank_le
    rw [finrank_euclideanSpace_fin] at hs hd
    omega
  obtain ⟨x,⟨hx,hl⟩,hne⟩ := exists_mem_ne_zero_of_ne_bot hk
  have hz : x 0 = 0 := LinearMap.mem_ker.mp hl
  have he : H.toEuclideanLin x = (1/9:ℝ) • x := by
    ext i
    change (H *ᵥ x.ofLp) i = (1/9:ℝ) * x i
    rw [H, D, mulVec_diagonal]
    fin_cases i <;> norm_num
    exact hz
  refine ⟨x,hx,norm_pos_iff.mpr hne,?_⟩
  rw [he, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 1/9)]

theorem middle_singular :
    sing H.toEuclideanLin finrank_euclideanSpace_fin (1 : Fin 3) = 1/9 := by
  let L := H.toEuclideanLin
  have hn : finrank ℝ V = 3 := finrank_euclideanSpace_fin
  obtain ⟨x,hx,hp,he⟩ := plane_witness _
    (axes_dim L hn 0 1 (by decide))
  obtain ⟨y,hy,hq,hf⟩ := plane_witness _
    (axes_dim L hn 1 2 (by decide))
  apply le_antisymm
  · exact le_of_mul_le_mul_right ((axis_bounds L hn 0 1 (by decide) x hx).1.trans_eq he) hp
  · exact le_of_mul_le_mul_right (hf.ge.trans (axis_bounds L hn 1 2 (by decide) y hy).2) hq

theorem rankCondition : ∀ R S : Mat, ProperMatrix R → ProperMatrix S →
    1 < (R * (1 : Mat) - S * H).rank := by
  apply (matrix_test (A := (1:Mat)) Matrix.PosDef.one H (by decide)).mpr
  left
  rw [inv_one, mul_one]
  exact middle_singular.trans_lt (by norm_num)

end Elastic.Example
