import ElasticExampleData

/-! Exact matrix expectations. Adjugate is the transpose of the cofactor
matrix, so the second identity controls every signed order-two minor. -/
noncomputable section
namespace Elastic.Example
open Matrix Elastic.Rank

theorem positive (k : Index) : 0 < weight k := by
  rcases k with ⟨i,j⟩
  fin_cases i <;> norm_num [weight, prob]

theorem normed : ∑ k : Index, weight k = 1 := by
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_two, weight, prob]

theorem mass_each (j : Fin 2) : ∑ i : Fin 4, weight (i,j) = 1/2 := by
  norm_num [Fin.sum_univ_four, weight, prob]

theorem avg_Q : (∑ i : Fin 4, prob i • Q i) = D (9/41) (3/5) (3/5) := by
  norm_num [Fin.sum_univ_four, prob, Q, D_add, D_smul]

theorem avg_Q_formula : (∑ i : Fin 4, prob i • Q i) =
    (2:ℝ) • (F * (1 + H)⁻¹) := by
  have hi : (1 + H)⁻¹ = D (1/82) (9/10) (9/10) := by
    apply Matrix.inv_eq_left_inv
    rw [← D_one]
    norm_num [H, D_add, D_mul]
  rw [avg_Q, hi]
  norm_num [F, D_mul, D_smul]

theorem avg_first : (∑ k : Index, weight k • atom k) = F := by
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_two,
    weight, prob, atom, Q, A, F, H, D_mul, D_add, D_smul]

theorem avg_second : (∑ k : Index, weight k • (atom k).adjugate) = F.adjugate := by
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_two,
    weight, prob, atom, Q, A, F, H, D_mul, D_adj, D_add, D_smul]

theorem avg_cofactor : (∑ k : Index, weight k • (atom k).adjugateᵀ) = F.adjugateᵀ := by
  norm_num [Fintype.sum_prod_type, Fin.sum_univ_four, Fin.sum_univ_two,
    weight, prob, atom, Q, A, F, H, D_mul, D_adj, D_t, D_add, D_smul]

theorem F_adjugate : F.adjugate = F⁻¹ := by
  symm
  apply Matrix.inv_eq_left_inv
  rw [adjugate_mul, F_det, one_smul]

theorem A_det (j : Fin 2) : (A j).det = 1 := by
  fin_cases j <;> norm_num [A, H_det, D_det]

theorem atom_det (k : Index) : (atom k).det = 1 := by
  rw [atom, det_mul, (Q_proper k.1).2, A_det, mul_one]

theorem avg_third : (∑ k : Index, weight k * (atom k).det) = F.det := by
  simp only [atom_det, mul_one, normed, F_det]

end Elastic.Example
