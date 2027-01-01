import ElasticRankInertia

/-! Passing from the separation test to the contraction hypothesis, including
the exchange of the two wells. The plane and gap work for every left rotation. -/
noncomputable section
namespace Elastic.Rank
open Module Submodule
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (H : E →ₗ[ℝ] E) {n : ℕ} (hn : finrank ℝ E = n)

def Contracts : Prop :=
  ∃ P : Submodule ℝ E, finrank ℝ P = 2 ∧ ∃ σ : ℝ, 0 < σ ∧
    ∀ R : E ≃ₗᵢ[ℝ] E, IsProper R → ∀ x ∈ P, ‖R (H x)‖ ≤ (1 - σ) * ‖x‖

omit [FiniteDimensional ℝ E] in
theorem contracts_of_bound (P : Submodule ℝ E) (hp : finrank ℝ P = 2)
    (c : ℝ) (hc : c < 1) (h : ∀ x ∈ P, ‖H x‖ ≤ c * ‖x‖) : Contracts H := by
  refine ⟨P,hp,1-c,by linarith,?_⟩
  intro R _ x hx
  rw [R.norm_map, sub_sub_cancel]
  exact h x hx

theorem contracts_iff_penultimate (h2 : 2 ≤ n) :
    Contracts H ↔ sing H hn ⟨n-2, by omega⟩ < 1 := by
  let i : Fin n := ⟨n-2, by omega⟩
  let j : Fin n := ⟨n-1, by omega⟩
  have hij : i < j := by change n-2 < n-1; omega
  constructor
  · rintro ⟨P,hp,σ,hσ,h⟩
    by_contra! hge
    have hi : 1 ≤ eig H hn i := by
      rw [← sq_sing]
      change 1 ≤ sing H hn i at hge
      nlinarith
    let L := innerₗ E (axes H hn j)
    have hr : finrank ℝ L.range ≤ 1 := by simpa using L.range.finrank_le
    have hdim := L.finrank_range_add_finrank_ker
    have hk : P ⊓ L.ker ≠ ⊥ := by
      intro hz
      have hu := P.finrank_sup_add_finrank_inf_eq L.ker
      rw [hz, finrank_bot] at hu
      have := (P ⊔ L.ker).finrank_le
      omega
    obtain ⟨x,⟨hx,hl⟩,hne⟩ := exists_mem_ne_zero_of_ne_bot hk
    have hzero : ⟪axes H hn j, x⟫ = 0 := LinearMap.mem_ker.mp hl
    have hlower : 0 ≤ ‖H x‖ ^ 2 - ‖x‖ ^ 2 := by
      rw [norm_defect H hn]
      apply Finset.sum_nonneg
      intro k _
      by_cases he : k = j
      · simp [he, hzero]
      · have hk' : k.val ≠ n-1 := fun hkj => he (Fin.ext hkj)
        have hki : k ≤ i := by change k.val ≤ n-2; omega
        exact mul_nonneg (sub_nonneg.mpr (hi.trans (eig_antitone H hn hki))) (sq_nonneg _)
    have hproper : IsProper (LinearIsometryEquiv.refl ℝ E) := by
      change LinearMap.det (LinearMap.id : E →ₗ[ℝ] E) = 1
      simp
    have hu : ‖H x‖ ≤ (1-σ) * ‖x‖ := h _ hproper x hx
    have hlt := hu.trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.mpr hne) (by linarith))
    exact hlt.not_ge (le_of_sq_le_sq (sub_nonneg.mp hlower) (norm_nonneg _))
  · intro h
    exact contracts_of_bound H _ (axes_dim H hn i j hij.ne) (sing H hn i) h
      (fun x hx => (axis_bounds H hn i j hij x hx).2)

variable {A B : E →ₗ[ℝ] E}

theorem contracts_after_swap (ha : SPD A) (hb : SPD B)
    (hs : Separated A B) (h2 : 2 ≤ finrank ℝ E) :
    Contracts (relative ha B) ∨ Contracts (relative hb A) := by
  have ht := (two_wells ha B rfl h2).mp hs
  obtain ⟨P,hp,c,_,h⟩ := uniform_of_test _ rfl h2 ht
  rcases h with ⟨hc,hx⟩ | ⟨hc,hx⟩
  · left
    exact contracts_of_bound _ P hp c hc hx
  · right
    let F := ha.equiv.symm.trans hb.equiv
    have hc0 : 0 < c := zero_lt_one.trans hc
    apply contracts_of_bound _ (P.map F.toLinearMap) ((F.finrank_map_eq P).trans hp)
      c⁻¹ ((inv_lt_one₀ hc0).mpr hc)
    rintro _ ⟨x,hpx,rfl⟩
    have hid : relative hb A (F.toLinearMap x) = x := by
      change ha.equiv (hb.equiv.symm (hb.equiv (ha.equiv.symm x))) = x
      rw [hb.equiv.symm_apply_apply, ha.equiv.apply_symm_apply]
    rw [hid, le_inv_mul_iff₀ hc0]
    exact hx x hpx

theorem penultimate_after_swap (ha : SPD A) (hb : SPD B)
    (hs : Separated A B) (h2 : 2 ≤ n) :
    sing (relative ha B) hn ⟨n-2, by omega⟩ < 1 ∨
    sing (relative hb A) hn ⟨n-2, by omega⟩ < 1 := by
  rw [← contracts_iff_penultimate _ hn h2, ← contracts_iff_penultimate _ hn h2]
  exact contracts_after_swap ha hb hs (by omega)

end Elastic.Rank
