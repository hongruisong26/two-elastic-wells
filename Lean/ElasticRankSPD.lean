import ElasticRankPlane

/-! Returning to the original wells and excluding rank zero for distinct SPD stretches. -/
noncomputable section
namespace Elastic.Rank
open Module Submodule
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A B : E →ₗ[ℝ] E}

def SPD (A : E →ₗ[ℝ] E) : Prop := A.IsSymmetric ∧ ∀ x : E, x ≠ 0 → 0 < ⟪A x,x⟫

omit [FiniteDimensional ℝ E] in
theorem SPD.injective (h : SPD A) : Function.Injective A := by
  intro x y hxy
  by_contra hn
  have hp := h.2 (x-y) (sub_ne_zero.mpr hn)
  rw [map_sub, hxy, sub_self, inner_zero_left] at hp
  exact lt_irrefl _ hp

def SPD.equiv (h : SPD A) : E ≃ₗ[ℝ] E := LinearEquiv.ofInjectiveEndo A h.injective

omit [FiniteDimensional ℝ E] in
theorem SPD.squares (ha : SPD A) (hb : SPD B) (h : ∀ x, ‖A x‖ = ‖B x‖) (x : E) :
    A (A x) = B (B x) := by
  refine ext_inner_right ℝ ?_
  intro y
  rw [ha.1 (A x) y, hb.1 (B x) y]
  rw [real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      real_inner_eq_norm_add_mul_self_sub_norm_mul_self_sub_norm_mul_self_div_two,
      ← map_add, ← map_add, h x, h y, h (x+y)]

omit [FiniteDimensional ℝ E] in
theorem SPD.same_axis (ha : SPD A) (hb : SPD B) (h : ∀ x, ‖A x‖ = ‖B x‖)
    {v : E} (hv : ‖v‖ = 1) {r : ℝ} (hr : A v = r • v) : A v = B v := by
  have hv0 : v ≠ 0 := norm_ne_zero_iff.mp (by rw [hv]; exact one_ne_zero)
  have hr0 := ha.2 v hv0
  rw [hr, real_inner_smul_left, real_inner_self_eq_norm_sq, hv, one_pow, mul_one] at hr0
  have hs := (ha.squares hb h v).symm
  rw [hr, map_smul, hr] at hs
  let z := B v - r • v
  have hz : B z = -(r • z) := by
    dsimp only [z]
    rw [map_sub, map_smul, hs, smul_sub, neg_sub]
  have hz0 : z = 0 := by
    by_contra hn
    have hp := hb.2 z hn
    rw [hz, inner_neg_left, real_inner_smul_left, real_inner_self_eq_norm_sq] at hp
    exact (neg_nonpos.mpr (mul_nonneg hr0.le (sq_nonneg _))).not_gt hp
  rw [hr]
  exact (sub_eq_zero.mp hz0).symm

theorem SPD.eq_of_norm (ha : SPD A) (hb : SPD B) (h : ∀ x, ‖A x‖ = ‖B x‖) : A = B := by
  let b := ha.1.eigenvectorBasis rfl
  apply b.toBasis.ext
  intro i
  have hi := ha.1.apply_eigenvectorBasis rfl i
  rw [RCLike.ofReal_real_eq_id] at hi
  exact ha.same_axis hb h (b.orthonormal.1 i) hi

def diff (A B : E →ₗ[ℝ] E) (R S : E ≃ₗᵢ[ℝ] E) : E →ₗ[ℝ] E :=
  R.toLinearMap.comp A - S.toLinearMap.comp B

def Separated (A B : E →ₗ[ℝ] E) : Prop :=
  ∀ R S : E ≃ₗᵢ[ℝ] E, IsProper R → IsProper S → 1 < finrank ℝ (diff A B R S).range

def ExactLink (A B : E →ₗ[ℝ] E) : Prop :=
  ∃ R S : E ≃ₗᵢ[ℝ] E, IsProper R ∧ IsProper S ∧ finrank ℝ (diff A B R S).range = 1

theorem distinct_rank_pos (ha : SPD A) (hb : SPD B) (hne : A ≠ B) (R S : E ≃ₗᵢ[ℝ] E) :
    0 < finrank ℝ (diff A B R S).range := by
  apply Nat.pos_of_ne_zero
  intro hz
  have hzero := LinearMap.range_eq_bot.mp (Submodule.finrank_eq_zero.mp hz)
  apply hne
  apply ha.eq_of_norm hb
  intro x
  have hd : R (A x) - S (B x) = 0 := LinearMap.congr_fun hzero x
  simpa using congrArg norm (sub_eq_zero.mp hd)

theorem exact_iff_not_separated (ha : SPD A) (hb : SPD B) (hne : A ≠ B) :
    ExactLink A B ↔ ¬Separated A B := by
  constructor
  · rintro ⟨R,S,hR,hS,he⟩ ht
    exact (ht R S hR hS).ne he.symm
  · intro ht
    unfold Separated at ht
    push Not at ht
    obtain ⟨R,S,hR,hS,hl⟩ := ht
    have := distinct_rank_pos ha hb hne R S
    exact ⟨R,S,hR,hS,by omega⟩

def relative (ha : SPD A) (B : E →ₗ[ℝ] E) := B.comp ha.equiv.symm.toLinearMap

theorem range_relative (ha : SPD A) (B : E →ₗ[ℝ] E) (R S : E ≃ₗᵢ[ℝ] E) :
    (diff A B R S).range = (R.toLinearMap - S.toLinearMap.comp (relative ha B)).range := by
  let D := R.toLinearMap - S.toLinearMap.comp (relative ha B)
  have hd : diff A B R S = D.comp A := by
    ext x
    change R (A x) - S (B x) = R (A x) - S (B (ha.equiv.symm (ha.equiv x)))
    rw [ha.equiv.symm_apply_apply]
  rw [hd]
  exact LinearMap.range_comp_of_range_eq_top D (LinearMap.range_eq_top.mpr ha.equiv.surjective)

theorem separated_iff_no_link (ha : SPD A) (B : E →ₗ[ℝ] E) :
    Separated A B ↔ ¬ Linked (relative ha B) := by
  constructor
  · rintro ht ⟨R,S,hR,hS,hl⟩
    have hp := ht R S hR hS
    rw [range_relative ha] at hp
    exact hl.not_gt hp
  · intro ht R S hR hS
    rw [range_relative ha]
    exact lt_of_not_ge (fun h => ht ⟨R,S,hR,hS,h⟩)

theorem two_wells (ha : SPD A) (B : E →ₗ[ℝ] E) {n : ℕ} (hn : finrank ℝ E = n) (h2 : 2 ≤ n) :
    Separated A B ↔ Test (relative ha B) hn h2 := by
  rw [separated_iff_no_link ha, no_link_iff_test _ hn h2]

theorem exact_rank_one (ha : SPD A) (hb : SPD B) (hne : A ≠ B)
    {n : ℕ} (hn : finrank ℝ E = n) (h2 : 2 ≤ n) :
    ExactLink A B ↔ sing (relative ha B) hn ⟨1, by omega⟩ ≤ 1 ∧
      1 ≤ sing (relative ha B) hn ⟨n-2, by omega⟩ := by
  rw [exact_iff_not_separated ha hb hne, two_wells ha B hn h2]
  simp only [Test, not_or, not_lt]
  exact and_comm

end Elastic.Rank
