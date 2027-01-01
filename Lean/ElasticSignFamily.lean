import ElasticSignNearest

open Elastic.Rank
open scoped RealInnerProductSpace
noncomputable section
namespace Elastic.Sign

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] {K : Set (E →L[ℝ] E)}

/-- From a compact family contracting a single two-plane, build all frames and
    uniform constants at once. There is no assumption on a chosen nearest map. -/
theorem finite_signs (h : SmallPhaseHypothesis K) (L₀ : ℝ) :
    ∃ τ b M : ℝ, 0 < τ ∧ 0 < b ∧ 0 < M ∧ ∃ m : ℕ, 0 < m ∧ ∃ e f : Fin m → E,
      (∀ i, Elastic.Frame.Good K τ (e i, f i)) ∧
      (∀ x, b * ‖x‖ ^ 2 ≤ ∑ i, (⟪x,e i⟫ ^ 2 + ⟪x,f i⟫ ^ 2)) ∧
      ∀ (i : Fin m) (Q F : E →L[ℝ] E), Q ∈ SO E → ‖F‖ ≤ L₀ → ∀ x y : ℝ,
        τ ^ 2 * label K F - M * defect K F ≤
          (1 - ⟪Q (e i),F (e i)⟫) * (1 - ⟪Q (f i),F (f i)⟫) -
            (-⟪Q (e i),F (f i)⟫) * (-⟪Q (f i),F (e i)⟫) ∧
        (x ^ 2 + y ^ 2) * (τ ^ 2 * label K F - M * defect K F) ≤
          x ^ 2 * (1 - ⟪Q (f i),F (f i)⟫) + y ^ 2 * (1 - ⟪Q (e i),F (e i)⟫) -
            x * y * ((-⟪Q (e i),F (f i)⟫) + (-⟪Q (f i),F (e i)⟫)) := by
  obtain ⟨τ,b,ht,hb,m,hm,e,f,hg,hcov⟩ := Elastic.Frame.finite_frames h
  obtain ⟨B,hB⟩ := h.2.1.exists_bound_of_continuousOn
    (continuous_id.continuousOn : ContinuousOn (fun A : E →L[ℝ] E => A) K)
  let L := max (max B L₀) 1
  have hL : 1 ≤ L := le_max_right _ _
  refine ⟨τ,b,4 * (1 + L),ht,hb,by linarith,m,hm,e,f,hg,hcov,?_⟩
  intro i Q F hq hf x y
  exact nearest_bounds h.1 h.2.1 (hg i) ht hq (L := L)
    (hf.trans ((le_max_right _ _).trans (le_max_left _ _)))
    (fun A hA => (hB A hA).trans ((le_max_left _ _).trans (le_max_left _ _)))
    hL le_rfl x y

end Elastic.Sign
