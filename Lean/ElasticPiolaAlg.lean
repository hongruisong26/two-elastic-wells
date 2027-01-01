import ElasticPiolaDef
import Mathlib.Tactic.Linarith

/-! Row expansion of the cofactor pairing and the signed cancellation of mixed derivatives. -/
noncomputable section
namespace Elastic.Piola
open scoped RealInnerProductSpace
open Finset Equiv
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]

def parity (σ : Perm ι) : ℝ := ((Perm.sign σ : ℤ) : ℝ)

theorem row_expansion (A : Matrix ι ι ℝ) (w : ι → ℝ) (r : ι) :
    (∑ j, A.adjugate j r * w j) =
      ∑ σ : Perm ι, parity σ * ((∏ i ∈ univ.erase r, A i (σ i)) * w (σ r)) := by
  have h := congrFun (Matrix.cramer_eq_adjugate_mulVec A.transpose w) r
  rw [← Matrix.adjugate_transpose, Matrix.cramer_apply, Matrix.det_apply'] at h
  refine h.symm.trans (sum_congr rfl ?_)
  intro σ _
  unfold parity
  congr 1
  rw [← prod_erase_mul _ _ (mem_univ r), Matrix.updateCol_self]
  congr 1
  refine prod_congr rfl fun i hi => ?_
  rw [Matrix.updateCol_ne (mem_erase.mp hi).1, Matrix.transpose_apply]

variable [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem pairing (b : OrthonormalBasis ι ℝ E) [FiniteDimensional ℝ E]
    (F G : E →L[ℝ] E) :
    (∑ j, ⟪cof b F (b j), G (b j)⟫) =
      ∑ r, ∑ σ : Perm ι, parity σ *
        ((∏ i ∈ univ.erase r, mat b F i (σ i)) * ⟪b r, G (b (σ r))⟫) := by
  simp_rw [← b.sum_inner_mul_inner (cof b F _) (G _)]
  rw [sum_comm]
  refine sum_congr rfl fun r _ => ?_
  simp_rw [real_inner_comm (b r) (cof b F _), inner_cof]
  exact row_expansion _ (fun j => ⟪b r, G (b j)⟫) r

theorem mixed_cancel (A : Matrix ι ι ℝ) (r k : ι) (hk : k ≠ r)
    (H : ι → ι → ℝ) (hs : ∀ i j, H i j = H j i) :
    (∑ σ : Perm ι, parity σ *
      ((∏ i ∈ (univ.erase r).erase k, A i (σ i)) * H (σ r) (σ k))) = 0 := by
  let T (σ : Perm ι) := parity σ *
    ((∏ i ∈ (univ.erase r).erase k, A i (σ i)) * H (σ r) (σ k))
  have h (σ : Perm ι) : T σ = -T (σ * swap r k) := by
    have hp : parity (σ * swap r k) = -parity σ := by
      simp [parity, Perm.sign_swap hk.symm, -Perm.sign_swap']
    have hm : (∏ i ∈ (univ.erase r).erase k, A i ((σ * swap r k) i)) =
        ∏ i ∈ (univ.erase r).erase k, A i (σ i) := by
      refine prod_congr rfl fun i hi => ?_
      rw [Perm.mul_apply, Equiv.swap_apply_of_ne_of_ne (mem_erase.mp (mem_erase.mp hi).2).1
        (mem_erase.mp hi).1]
    unfold T
    rw [hp, hm, Perm.mul_apply, Perm.mul_apply, swap_apply_left, swap_apply_right, hs (σ k),
      neg_mul, neg_neg]
  have he : (∑ σ, T σ) = -(∑ σ, T σ) := by
    rw [← sum_neg_distrib]
    exact Fintype.sum_equiv (Equiv.mulRight (swap r k)) _ _ h
  change (∑ σ, T σ) = 0
  linarith

end Elastic.Piola
