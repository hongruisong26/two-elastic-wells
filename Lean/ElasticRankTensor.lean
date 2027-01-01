import ElasticRankCompact

/-! The unnormalized orbit criterion and a normalized rank-one tensor witness. -/
noncomputable section
namespace Elastic.Rank
open Module Submodule
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable {A B : E →ₗ[ℝ] E}

theorem orbit_test (ha : SPD A) (B : E →ₗ[ℝ] E) {n : ℕ} (hn : finrank ℝ E = n) (h2 : 2 ≤ n) :
    (∀ F ∈ orbit A, ∀ G ∈ orbit B, 1 < finrank ℝ (F.toLinearMap - G.toLinearMap).range) ↔
      sing (relative ha B) hn ⟨n-2, by omega⟩ < 1 ∨ 1 < sing (relative ha B) hn ⟨1, by omega⟩ :=
  (separation_on_orbits A B).symm.trans (two_wells ha B hn h2)

theorem tensor_of_rank_one (D : E →ₗ[ℝ] E) (h : finrank ℝ D.range = 1) :
    ∃ a e : E, a ≠ 0 ∧ ‖e‖ = 1 ∧ ∀ x : E, D x = ⟪e,x⟫ • a := by
  have hne : D.range ≠ ⊥ := (Submodule.isAtom_iff_finrank_eq_one.mpr h).ne_bot
  obtain ⟨u,hu,hu0⟩ := Submodule.exists_mem_ne_zero_of_ne_bot hne
  have hs := eq_span_singleton_of_mem_of_finrank_eq_one h hu hu0
  obtain ⟨y,hy⟩ := hu
  let w := LinearMap.adjoint D u
  have hw : w ≠ 0 := by
    intro hz
    have he : ⟪w,y⟫ = ⟪u,D y⟫ := LinearMap.adjoint_inner_left D y u
    rw [hz, inner_zero_left, hy, real_inner_self_eq_norm_sq] at he
    exact (sq_pos_of_ne_zero (norm_ne_zero_iff.mpr hu0)).ne he
  let e := ‖w‖⁻¹ • w
  have he : ‖e‖ = 1 := norm_smul_inv_norm hw
  have hk (x : E) (hx : ⟪e,x⟫ = 0) : D x = 0 := by
    have hi : ⟪u,D x⟫ = 0 := by
      change ⟪‖w‖⁻¹ • w,x⟫ = 0 at hx
      rw [real_inner_smul_left] at hx
      rw [← LinearMap.adjoint_inner_left]
      exact (mul_eq_zero.mp hx).resolve_left (inv_ne_zero (norm_ne_zero_iff.mpr hw))
    have hx' : D x ∈ ℝ ∙ u := hs ▸ LinearMap.mem_range_self D x
    obtain ⟨c,hc⟩ := mem_span_singleton.mp hx'
    rw [← hc, real_inner_smul_right, real_inner_self_eq_norm_sq] at hi
    have hc0 := (mul_eq_zero.mp hi).resolve_right (pow_ne_zero 2 (norm_ne_zero_iff.mpr hu0))
    rw [← hc, hc0, zero_smul]
  have heq (x : E) : D x = ⟪e,x⟫ • D e := by
    have hz := hk (x - ⟪e,x⟫ • e) (by
      rw [inner_sub_right, real_inner_smul_right, real_inner_self_eq_norm_sq, he]
      simp)
    rw [map_sub, map_smul] at hz
    exact sub_eq_zero.mp hz
  refine ⟨D e,e,?_,he,heq⟩
  intro hz
  apply hu0
  rw [← hy, heq y, hz, smul_zero]

theorem laminate_witness (ha : SPD A) (hb : SPD B) (hne : A ≠ B) (hs : ¬Separated A B) :
    ∃ F ∈ orbit A, ∃ G ∈ orbit B, ∃ a e : E, a ≠ 0 ∧ ‖e‖ = 1 ∧
      ∀ x : E, F x - G x = ⟪e,x⟫ • a := by
  obtain ⟨R,S,hR,hS,hr⟩ := (exact_iff_not_separated ha hb hne).mpr hs
  let F := R.toLinearMap.toContinuousLinearMap.comp A.toContinuousLinearMap
  let G := S.toLinearMap.toContinuousLinearMap.comp B.toContinuousLinearMap
  refine ⟨F, (mem_orbit A F).mpr ⟨R,hR,fun _ => rfl⟩,
    G, (mem_orbit B G).mpr ⟨S,hS,fun _ => rfl⟩, ?_⟩
  exact tensor_of_rank_one (diff A B R S) hr

end Elastic.Rank
