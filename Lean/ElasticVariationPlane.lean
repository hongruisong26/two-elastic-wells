import ElasticRankCompact
import ElasticRotation
import Mathlib.Tactic.Module

/-! A rotation in an arbitrary orthonormal pair. We compose two line
reflections to obtain determinant +1 in every ambient dimension. -/
noncomputable section
namespace Elastic.Variation
open Module Submodule Real
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem unit_mix {e d : E} (he : ‖e‖ = 1) (hd : ‖d‖ = 1)
    (ho : ⟪e,d⟫ = 0) (s : ℝ) : ‖cos s • e + sin s • d‖ = 1 := by
  have he' : ⟪e,e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hd' : ⟪d,d⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hd, one_pow]
  have ho' : ⟪d,e⟫ = 0 := by rw [real_inner_comm, ho]
  apply (sq_eq_sq₀ (norm_nonneg _) zero_le_one).mp
  rw [← real_inner_self_eq_norm_sq]
  simp only [inner_add_left, inner_add_right, real_inner_smul_left,
    real_inner_smul_right, he', hd', ho, ho']
  nlinarith [Real.cos_sq_add_sin_sq s]

omit [FiniteDimensional ℝ E] in
private theorem line_formula {e : E} (he : ‖e‖ = 1) (x : E) :
    (ℝ ∙ e).reflection x = (2 * ⟪e,x⟫) • e - x := by
  rw [reflection_singleton_apply, he]
  simp [two_smul, two_mul, add_smul]

private theorem twice_proper {e u : E} (he : ‖e‖ = 1) (hu : ‖u‖ = 1) :
    Elastic.Rank.IsProper ((ℝ ∙ e).reflection.trans (ℝ ∙ u).reflection) := by
  have het : e ≠ 0 := norm_ne_zero_iff.mp (he.symm ▸ one_ne_zero)
  have hut : u ≠ 0 := norm_ne_zero_iff.mp (hu.symm ▸ one_ne_zero)
  have hdim : finrank ℝ (ℝ ∙ u)ᗮ = finrank ℝ (ℝ ∙ e)ᗮ := by
    have h₁ := (ℝ ∙ e).finrank_add_finrank_orthogonal
    have h₂ := (ℝ ∙ u).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton het] at h₁
    rw [finrank_span_singleton hut] at h₂
    omega
  change LinearMap.det ((ℝ ∙ u).reflection.toLinearMap.comp
    (ℝ ∙ e).reflection.toLinearMap) = 1
  rw [LinearMap.det_comp, det_reflection, det_reflection, hdim, ← mul_pow]
  simp

/-- Rotate the e,d coordinates by t and preserve the orthogonal complement. -/
theorem plane {e d : E} (he : ‖e‖ = 1) (hd : ‖d‖ = 1) (ho : ⟪e,d⟫ = 0) (t : ℝ) :
    ∃ R ∈ Elastic.Rank.SO E, ∀ x : E, R x = x +
      (cos t * ⟪e,x⟫ - sin t * ⟪d,x⟫ - ⟪e,x⟫) • e +
      (sin t * ⟪e,x⟫ + cos t * ⟪d,x⟫ - ⟪d,x⟫) • d := by
  let s := t/2
  let u := cos s • e + sin s • d
  have hu : ‖u‖ = 1 := unit_mix he hd ho s
  let W := (ℝ ∙ e).reflection.trans (ℝ ∙ u).reflection
  refine ⟨W.toLinearMap.toContinuousLinearMap, ⟨twice_proper he hu, W.norm_map⟩, ?_⟩
  intro x
  have he' : ⟪e,e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have ho' : ⟪d,e⟫ = 0 := by rw [real_inner_comm, ho]
  have hu' : ⟪u,(ℝ ∙ e).reflection x⟫ = cos s * ⟪e,x⟫ - sin s * ⟪d,x⟫ := by
    rw [line_formula he]
    unfold u
    simp only [inner_add_left, inner_sub_right, real_inner_smul_left,
      real_inner_smul_right, he', ho']
    ring
  have hc : cos t = 2 * cos s ^ 2 - 1 := by
    rw [← Real.cos_two_mul, show 2 * s = t by unfold s; ring]
  have hc' : cos t = 1 - 2 * sin s ^ 2 := by
    rw [hc]
    nlinarith [Real.cos_sq_add_sin_sq s]
  have hs : sin t = 2 * sin s * cos s := by
    rw [← Real.sin_two_mul, show 2 * s = t by unfold s; ring]
  change (ℝ ∙ u).reflection ((ℝ ∙ e).reflection x) = _
  rw [line_formula hu, hu', line_formula he, hs]
  nth_rw 1 [hc]
  rw [hc']
  unfold u
  module

end Elastic.Variation
