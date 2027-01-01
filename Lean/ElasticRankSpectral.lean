import ElasticRank

/-! The singular values used below are exactly the square roots of the sorted
eigenvalues of the real Gram operator, with multiplicity and zero-based indices. -/
noncomputable section
namespace Elastic.Rank
open Module Submodule
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (H : E →ₗ[ℝ] E) {n : ℕ} (hn : finrank ℝ E = n)

def eig : Fin n → ℝ := H.isSymmetric_adjoint_comp_self.eigenvalues hn

def axes : OrthonormalBasis (Fin n) ℝ E :=
  H.isSymmetric_adjoint_comp_self.eigenvectorBasis hn

def sing (i : Fin n) := Real.sqrt (eig H hn i)

set_option maxRecDepth 4096 in
theorem gram_axis (i : Fin n) :
    (LinearMap.adjoint H ∘ₗ H) (axes H hn i) = eig H hn i • axes H hn i :=
  by
    have hv := H.isSymmetric_adjoint_comp_self.apply_eigenvectorBasis hn i
    rw [RCLike.ofReal_real_eq_id] at hv
    exact hv

theorem eigen_norm (i : Fin n) : ‖H (axes H hn i)‖ ^ 2 = eig H hn i := by
  rw [← real_inner_self_eq_norm_sq, ← LinearMap.adjoint_inner_left]
  change ⟪(LinearMap.adjoint H ∘ₗ H) (axes H hn i), axes H hn i⟫ = _
  rw [gram_axis, real_inner_smul_left, real_inner_self_eq_norm_sq,
    (axes H hn).orthonormal.1 i]
  simp

theorem sq_sing (i : Fin n) : sing H hn i ^ 2 = eig H hn i :=
  Real.sq_sqrt (by rw [← eigen_norm]; exact sq_nonneg _)

theorem sing_eq_norm (i : Fin n) : sing H hn i = ‖H (axes H hn i)‖ := by
  rw [sing, ← eigen_norm, Real.sqrt_sq (norm_nonneg _)]

theorem sing_antitone : Antitone (sing H hn) :=
  fun _ _ hij => Real.sqrt_le_sqrt (H.isSymmetric_adjoint_comp_self.eigenvalues_antitone hn hij)

theorem eig_antitone : Antitone (eig H hn) :=
  H.isSymmetric_adjoint_comp_self.eigenvalues_antitone hn

theorem norm_defect (x : E) : ‖H x‖ ^ 2 - ‖x‖ ^ 2 =
    ∑ i : Fin n, (eig H hn i - 1) * ⟪axes H hn i, x⟫ ^ 2 := by
  let b := axes H hn
  let T := LinearMap.adjoint H ∘ₗ H
  have hid : ⟪T x, x⟫ = ‖H x‖ ^ 2 := by
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
  rw [← hid, ← real_inner_self_eq_norm_sq, ← b.sum_inner_mul_inner (T x) x,
      ← b.sum_inner_mul_inner x x, ← Finset.sum_sub_distrib]
  refine Finset.sum_congr rfl ?_
  intro i _
  have hsym : ⟪T x, b i⟫ = ⟪x, T (b i)⟫ := H.isSymmetric_adjoint_comp_self x (b i)
  have haxis : T (b i) = eig H hn i • b i := gram_axis H hn i
  rw [hsym, haxis, real_inner_smul_right, real_inner_comm x (b i)]
  dsimp [b]
  ring

theorem iso_of_middle (h2 : 2 ≤ n)
    (hu : eig H hn ⟨1, by omega⟩ ≤ 1) (hl : 1 ≤ eig H hn ⟨n-2, by omega⟩) :
    IsoHyperplane H := by
  let i : Fin n := ⟨0, by omega⟩
  let j : Fin n := ⟨n-1, by omega⟩
  have hij : i ≠ j := by simp [i,j]; omega
  have hi : 1 ≤ eig H hn i := hl.trans (eig_antitone H hn (show i ≤ ⟨n-2, by omega⟩ from Nat.zero_le _))
  have hj : eig H hn j ≤ 1 :=
    (eig_antitone H hn (show (⟨1, by omega⟩ : Fin n) ≤ j from (by simp [j]; omega))).trans hu
  let b := axes H hn
  let a := Real.sqrt (eig H hn i - 1)
  let c := Real.sqrt (1 - eig H hn j)
  let L := a • innerₗ E (b i) - c • innerₗ E (b j)
  have hL : finrank ℝ L.range ≤ 1 := by simpa using L.range.finrank_le
  have hd := L.finrank_range_add_finrank_ker
  obtain ⟨K,hK,hsub⟩ := shrink_to_hyperplane (by omega) L.ker (by omega)
  refine ⟨K,hK,?_⟩
  intro x hx
  have hxL : a * ⟪b i,x⟫ - c * ⟪b j,x⟫ = 0 := LinearMap.mem_ker.mp (hsub hx)
  have heq := congrArg (fun t : ℝ => t ^ 2) (sub_eq_zero.mp hxL)

  rw [mul_pow, mul_pow, show a ^ 2 = eig H hn i - 1 from Real.sq_sqrt (sub_nonneg.mpr hi),
      show c ^ 2 = 1 - eig H hn j from Real.sq_sqrt (sub_nonneg.mpr hj)] at heq
  let f := fun k : Fin n => (eig H hn k - 1) * ⟪b k,x⟫ ^ 2
  have hz : ∑ k : Fin n, f k = f i + f j := by
    rw [← Finset.sum_pair (f := f) hij]
    symm
    apply Finset.sum_subset (Finset.subset_univ _)
    intro k _ hk
    simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hk
    have ho : (⟨1, by omega⟩ : Fin n) ≤ k := by
      have hk0 : k.val ≠ 0 := fun h => hk.1 (Fin.ext h)
      change 1 ≤ k.val
      omega
    have hp : k ≤ (⟨n-2, by omega⟩ : Fin n) := by
      have hkn : k.val ≠ n-1 := fun h => hk.2 (Fin.ext h)
      change k.val ≤ n-2
      omega
    have hv := le_antisymm ((eig_antitone H hn ho).trans hu) (hl.trans (eig_antitone H hn hp))
    simp [f, hv]
  have hs : ‖H x‖ ^ 2 - ‖x‖ ^ 2 = 0 := by
    rw [norm_defect H hn]
    change ∑ k : Fin n, f k = 0
    rw [hz]
    dsimp only [f]
    linarith
  nlinarith [norm_nonneg (H x), norm_nonneg x]

end Elastic.Rank
