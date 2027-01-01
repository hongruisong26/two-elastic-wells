import ElasticExampleWells
import Mathlib.Analysis.Convex.Combination

/-! The lifted barycentre lies in the actual convex hull of the lifted wells. -/
noncomputable section
namespace Elastic.Example
open Matrix

/-- All minors of a real 3 by 3 matrix, with the order-two entries
indexed and signed as in the cofactor matrix. -/
def minors (M : Mat) : Mat × Mat × ℝ := (M, M.adjugateᵀ, M.det)

def polyHull (K : Set Mat) : Set Mat := {M | minors M ∈ convexHull ℝ (minors '' K)}

theorem avg_minors :
    (∑ k : Index, weight k • minors (atom k)) = minors F := by
  refine Prod.ext ?_ (Prod.ext ?_ ?_)
  · simpa only [Prod.fst_sum, Prod.smul_fst, minors] using avg_first
  · simpa only [Prod.fst_sum, Prod.snd_sum, Prod.smul_fst, Prod.smul_snd, minors] using avg_cofactor
  · simpa only [Prod.snd_sum, Prod.smul_snd, minors, smul_eq_mul] using avg_third

theorem in_polyHull : F ∈ polyHull W :=
  mem_convexHull_of_exists_fintype weight (fun k => minors (atom k))
    (fun k => (positive k).le) normed
    (fun k => Set.mem_image_of_mem _ (atom_mem k)) avg_minors

theorem strict_polyHull : W ⊂ polyHull W := by
  refine ⟨fun M hM => subset_convexHull ℝ _ (Set.mem_image_of_mem _ hM), ?_⟩
  exact fun h => outside (h in_polyHull)

theorem first_formula : (∑ k : Index, weight k • atom k) =
    (∑ i : Fin 4, prob i • Q i) * ((1/2 : ℝ) • ((1:Mat) + H)) := by
  rw [avg_first, avg_Q, ← D_one]
  norm_num [H, F, D_mul, D_smul, D_add]

theorem second_formula : (∑ k : Index, weight k • (atom k).adjugateᵀ) =
    (∑ i : Fin 4, prob i • Q i) * ((1/2 : ℝ) • ((1:Mat) + H⁻¹)) := by
  have hi : H⁻¹ = H.adjugate := Matrix.inv_eq_left_inv
    (by rw [adjugate_mul, H_det, one_smul])
  rw [avg_cofactor, avg_Q, hi, ← D_one]
  norm_num [H, F, D_mul, D_adj, D_t, D_smul, D_add]

end Elastic.Example
