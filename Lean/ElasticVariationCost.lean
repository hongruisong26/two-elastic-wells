import ElasticVariationPlane

/-! Exact two-coordinate cost of a competitor in SO. -/
noncomputable section
namespace Elastic.Variation
open Elastic.Rank Elastic.Analysis Real
open scoped RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]

omit [FiniteDimensional ℝ E] in
private theorem pair_difference {e d : E} (he : ‖e‖ = 1) (hd : ‖d‖ = 1)
    (ho : ⟪e,d⟫ = 0) (w : E) (x y t : ℝ) :
    ‖w + (cos t * x - sin t * y - x) • e + (sin t * x + cos t * y - y) • d‖ ^ 2 -
      ‖w‖ ^ 2 = pairCost ⟪e,w⟫ ⟪d,w⟫ x y t - pairCost ⟪e,w⟫ ⟪d,w⟫ x y 0 := by
  have he' : ⟪e,e⟫ = 1 := by rw [real_inner_self_eq_norm_sq, he, one_pow]
  have hd' : ⟪d,d⟫ = 1 := by rw [real_inner_self_eq_norm_sq, hd, one_pow]
  have ho' : ⟪d,e⟫ = 0 := by rw [real_inner_comm, ho]
  have hwe : ⟪w,e⟫ = ⟪e,w⟫ := real_inner_comm _ _
  have hwd : ⟪w,d⟫ = ⟪d,w⟫ := real_inner_comm _ _
  rw [← real_inner_self_eq_norm_sq, ← real_inner_self_eq_norm_sq]
  simp only [pairCost, cos_zero, sin_zero, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right, he', hd', ho, ho', hwe, hwd]
  ring

/-- A single proper competitor works simultaneously for every x and y.
Here y will be the deformed position at x. -/
theorem competitor {Q : E →L[ℝ] E} (hq : Q ∈ SO E)
    {e d : E} (he : ‖e‖ = 1) (hd : ‖d‖ = 1) (ho : ⟪e,d⟫ = 0) (t : ℝ) :
    ∃ R ∈ SO E, ∀ x y : E, ‖R x - y‖ ^ 2 - ‖Q x - y‖ ^ 2 =
      pairCost ⟪Q e,Q x-y⟫ ⟪Q d,Q x-y⟫ ⟪e,x⟫ ⟪d,x⟫ t -
      pairCost ⟪Q e,Q x-y⟫ ⟪Q d,Q x-y⟫ ⟪e,x⟫ ⟪d,x⟫ 0 := by
  obtain ⟨W,hw,hW⟩ := plane he hd ho t
  have hq' : LinearMap.det Q.toLinearMap = 1 := hq.1
  have hw' : LinearMap.det W.toLinearMap = 1 := hw.1
  have ortho : ⟪Q e,Q d⟫ = 0 :=
    (show E →ₗᵢ[ℝ] E from ⟨Q.toLinearMap,hq.2⟩).inner_map_map e d |>.trans ho
  refine ⟨Q.comp W, ⟨?_, ?_⟩, ?_⟩
  · change LinearMap.det (Q.toLinearMap.comp W.toLinearMap) = 1
    rw [LinearMap.det_comp, hq', hw', mul_one]
  · intro x
    rw [ContinuousLinearMap.comp_apply, hq.2, hw.2]
  · intro x y
    rw [ContinuousLinearMap.comp_apply, hW, map_add, map_add, map_smul, map_smul,
      add_sub_right_comm, add_sub_right_comm (Q x)]
    exact pair_difference ((hq.2 _).trans he) ((hq.2 _).trans hd) ortho
      (Q x - y) ⟪e,x⟫ ⟪d,x⟫ t

end Elastic.Variation
