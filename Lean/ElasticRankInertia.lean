import ElasticRankSPD

/-! Inertia indices via the explicit orthonormal diagonalization of H* H - I. -/
noncomputable section
namespace Elastic.Rank
open Module Submodule
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (H : E →ₗ[ℝ] E) {n : ℕ} (hn : finrank ℝ E = n)

theorem defect_axes (i : Fin n) :
    ((LinearMap.adjoint H ∘ₗ H) - (LinearMap.id : E →ₗ[ℝ] E)) (axes H hn i) =
      (eig H hn i - 1) • axes H hn i := by
  rw [LinearMap.sub_apply, gram_axis, LinearMap.id_apply, sub_smul, one_smul]

def positiveIndex : ℕ := (Finset.univ.filter (fun i : Fin n => 0 < eig H hn i - 1)).card

def negativeIndex : ℕ := (Finset.univ.filter (fun i : Fin n => eig H hn i - 1 < 0)).card

theorem pos_le_one (h2 : 2 ≤ n) :
    positiveIndex H hn ≤ 1 ↔ eig H hn ⟨1, by omega⟩ ≤ 1 := by
  simp only [positiveIndex, Finset.card_le_one, Finset.mem_filter, Finset.mem_univ, true_and,
    sub_pos]
  let i : Fin n := ⟨1, by omega⟩
  let j : Fin n := ⟨0, by omega⟩
  constructor
  · intro h
    by_contra! hc
    have hj : 1 < eig H hn j := hc.trans_le (eig_antitone H hn (show j ≤ i from Nat.zero_le _))
    have he : (0 : ℕ) = 1 := congrArg Fin.val (h j hj i hc)
    omega
  · intro h a ha b hb
    have hz : ∀ k : Fin n, 1 < eig H hn k → k.val = 0 := by
      intro k hk
      by_contra hnz
      have hik : i ≤ k := by change 1 ≤ k.val; omega
      exact hk.not_ge ((eig_antitone H hn hik).trans h)
    exact Fin.ext ((hz a ha).trans (hz b hb).symm)

theorem neg_le_one (h2 : 2 ≤ n) :
    negativeIndex H hn ≤ 1 ↔ 1 ≤ eig H hn ⟨n-2, by omega⟩ := by
  simp only [negativeIndex, Finset.card_le_one, Finset.mem_filter, Finset.mem_univ, true_and,
    sub_neg]
  let i : Fin n := ⟨n-2, by omega⟩
  let j : Fin n := ⟨n-1, by omega⟩
  constructor
  · intro h
    by_contra! hc
    have hij : i ≤ j := by change n-2 ≤ n-1; omega
    have hj : eig H hn j < 1 := (eig_antitone H hn hij).trans_lt hc
    have he : n-1 = n-2 := congrArg Fin.val (h j hj i hc)
    omega
  · intro h a ha b hb
    have hz : ∀ k : Fin n, eig H hn k < 1 → k.val = n-1 := by
      intro k hk
      by_contra hnz
      have hki : k ≤ i := by change k.val ≤ n-2; omega
      exact hk.not_ge (h.trans (eig_antitone H hn hki))
    exact Fin.ext ((hz a ha).trans (hz b hb).symm)

theorem hyperplane_iff_inertia (h2 : 2 ≤ n) :
    IsoHyperplane H ↔ positiveIndex H hn ≤ 1 ∧ negativeIndex H hn ≤ 1 := by
  rw [pos_le_one H hn h2, neg_le_one H hn h2]
  constructor
  · intro h
    have ht : ¬Test H hn h2 :=
      fun ht => definite_excludes_hyperplane H (definite_of_uniform H (uniform_of_test H hn h2 ht)) h
    have ⟨hl,hu⟩ := not_or.mp ht
    constructor
    · rw [← sq_sing]
      have hz : 0 ≤ sing H hn ⟨1, by omega⟩ := Real.sqrt_nonneg _
      nlinarith [le_of_not_gt hu]
    · rw [← sq_sing]
      nlinarith [le_of_not_gt hl]
  · exact fun h => iso_of_middle H hn h2 h.1 h.2

theorem linked_iff_inertia (h2 : 2 ≤ n) :
    Linked H ↔ positiveIndex H hn ≤ 1 ∧ negativeIndex H hn ≤ 1 := by
  rw [linked_iff_hyperplane H (by omega), hyperplane_iff_inertia H hn h2]

variable {A B : E →ₗ[ℝ] E}

theorem two_wells_three (ha : SPD A) (B : E →ₗ[ℝ] E) (h3 : finrank ℝ E = 3) :
    Separated A B ↔ sing (relative ha B) h3 ⟨1, by decide⟩ ≠ 1 := by
  rw [two_wells ha B h3 (by decide)]
  exact ne_iff_lt_or_gt.symm

theorem exact_rank_one_inertia (ha : SPD A) (hb : SPD B) (hne : A ≠ B)
    (h2 : 2 ≤ n) : ExactLink A B ↔ positiveIndex (relative ha B) hn ≤ 1 ∧
      negativeIndex (relative ha B) hn ≤ 1 := by
  rw [exact_iff_not_separated ha hb hne, separated_iff_no_link ha, not_not,
      linked_iff_inertia _ hn h2]

end Elastic.Rank
