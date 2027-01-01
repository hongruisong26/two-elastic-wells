import ElasticExampleRank

/-! The signs of the three coefficients aᵢ use the actual sorted singular
values defined by the real Gram operator. -/
noncomputable section
namespace Elastic.Example
open Matrix Module Elastic.Rank
local notation "V" => EuclideanSpace ℝ (Fin 3)

def singular : Fin 3 → ℝ := sing H.toEuclideanLin finrank_euclideanSpace_fin

private theorem gram_value {v : V} {c : ℝ}
    (hg : (LinearMap.adjoint H.toEuclideanLin ∘ₗ H.toEuclideanLin) v = c • v)
    {k : Fin 3} (hk : v k ≠ 0) :
    c = (![81, 1/9, 1/9] k : ℝ) ^ 2 := by
  have hs : LinearMap.adjoint H.toEuclideanLin = H.toEuclideanLin := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, show Hᵀ = H from D_t _ _ _]
  rw [hs, LinearMap.comp_apply] at hg
  have h := congrArg (fun y : V => y k) hg
  change (H *ᵥ (H *ᵥ v.ofLp)) k = c * v k at h
  rw [H, D, mulVec_diagonal, mulVec_diagonal, ← mul_assoc, ← pow_two] at h
  exact mul_right_cancel₀ hk h.symm

theorem singular_options (i : Fin 3) : singular i = 81 ∨ singular i = 1/9 := by
  let b := axes H.toEuclideanLin (finrank_euclideanSpace_fin (n := 3))
  have hn : ∃ k : Fin 3, b i k ≠ 0 := by
    by_contra! h
    have hz : b i = 0 := by ext k; exact h k
    have h1 := b.orthonormal.1 i
    rw [hz, norm_zero] at h1
    exact zero_ne_one h1
  obtain ⟨k,hk⟩ := hn
  have h := gram_value (gram_axis H.toEuclideanLin finrank_euclideanSpace_fin i) hk
  have hp : 0 ≤ (![81,1/9,1/9] k : ℝ) := by fin_cases k <;> norm_num
  unfold singular sing
  rw [h, Real.sqrt_sq hp]
  fin_cases k <;> norm_num

theorem all_negative (i : Fin 3) :
    (1 - singular i) * (1 - H.det / singular i) < 0 := by
  rw [H_det]
  rcases singular_options i with h | h <;> rw [h] <;> norm_num

theorem ordered_spectrum : singular = ![81, 1/9, 1/9] := by
  have ha : Antitone singular := sing_antitone _ _
  have hmid : singular 1 = 1/9 := middle_singular
  have hlast : singular 2 = 1/9 := by
    rcases singular_options 2 with hh | hh
    · linarith [ha (show (1 : Fin 3) ≤ 2 by decide)]
    · exact hh
  have hfirst : singular 0 = 81 := by
    rcases singular_options 0 with hh | hh
    · exact hh
    let x : V := WithLp.toLp 2 ![1,0,0]
    have hx : x ≠ 0 := by
      intro hz
      have hy := congrArg (fun v : V => v 0) hz
      norm_num [x] at hy
    have hbig : H.toEuclideanLin x = (81 : ℝ) • x := by
      ext k
      change (H *ᵥ x.ofLp) k = (81 : ℝ) * x k
      rw [H, D, mulVec_diagonal]
      fin_cases k <;> norm_num [x]
    have h0 : ‖H.toEuclideanLin x‖ ^ 2 - ‖x‖ ^ 2 ≤ 0 := by
      rw [norm_defect H.toEuclideanLin (finrank_euclideanSpace_fin (n := 3))]
      apply Finset.sum_nonpos
      intro i _
      refine mul_nonpos_of_nonpos_of_nonneg (sub_nonpos.mpr ?_) (sq_nonneg _)
      have hi := eig_antitone H.toEuclideanLin finrank_euclideanSpace_fin
        (show (0 : Fin 3) ≤ i from Fin.zero_le _)
      apply hi.trans
      rw [← sq_sing]
      change singular 0 ^ 2 ≤ 1
      rw [hh]
      norm_num
    rw [hbig, norm_smul, Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 81)] at h0
    nlinarith [sq_pos_of_pos (norm_pos_iff.mpr hx)]
  funext k
  fin_cases k
  · exact hfirst
  · exact hmid
  · exact hlast

end Elastic.Example
