import ElasticFrameTilt

open Metric Module
open scoped RealInnerProductSpace
noncomputable section
namespace Elastic.Frame
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {K : Set (E →L[ℝ] E)}

/-- Choose an orthonormal pair in the original common plane, retaining its gap. -/
theorem initial_pair {P : Submodule ℝ E} (hP : finrank ℝ P = 2) {σ : ℝ}
    (gap : ∀ A ∈ K, ∀ x ∈ P, ‖A x‖ ≤ (1-σ) * ‖x‖) :
    ∃ e f : E, Good K σ (e,f) := by
  let B : OrthonormalBasis (Fin 2) ℝ P :=
    (stdOrthonormalBasis ℝ P).reindex (finCongr hP)
  refine ⟨B 0, B 1, B.orthonormal.1 0, B.orthonormal.1 1, ?_, ?_⟩
  · exact B.orthonormal.2 (by decide : (0 : Fin 2) ≠ 1)
  · intro A hA s t
    exact gap A hA _ (P.add_mem (P.smul_mem s (B 0).property) (P.smul_mem t (B 1).property))

/-- A strictly positive continuous sum of squared projections on the unit
    sphere gives a quantitative lower bound on the entire space. -/
theorem quadratic_min {W : E → ℝ} (hc : Continuous W)
    (hs : ∀ c : ℝ, ∀ x, W (c • x) = c ^ 2 * W x)
    (h0 : W 0 = 0) (hne : (sphere (0 : E) 1).Nonempty)
    (hp : ∀ x ∈ sphere (0 : E) 1, 0 < W x) :
    ∃ b : ℝ, 0 < b ∧ ∀ x, b * ‖x‖ ^ 2 ≤ W x := by
  obtain ⟨y,hy,hm⟩ := (isCompact_sphere (0 : E) 1).exists_isMinOn hne hc.continuousOn
  refine ⟨W y, hp y hy, ?_⟩
  intro x
  by_cases hx : x = 0
  · simp [hx, h0]
  have ht : 0 < ‖x‖ := norm_pos_iff.mpr hx
  have hz : ‖x‖⁻¹ • x ∈ sphere (0 : E) 1 := by
    rw [mem_sphere, dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity),
      inv_mul_cancel₀ ht.ne']
  have h₁ : W y ≤ W (‖x‖⁻¹ • x) := hm hz
  calc
    _ ≤ W (‖x‖⁻¹ • x) * ‖x‖ ^ 2 := mul_le_mul_of_nonneg_right h₁ (sq_nonneg _)
    _ = _ := by rw [hs]; field_simp

/-- The second column can remain fixed throughout the finite covering. -/
theorem select_frames {σ : ℝ} (hK : IsCompact K) (hσ : 0 < σ)
    {e f : E} (h : Good K σ (e,f)) :
    ∃ b : ℝ, 0 < b ∧ ∃ m : ℕ, 0 < m ∧ ∃ w : Fin m → E,
      (∀ i, Good K (σ / 2) (w i, f)) ∧
      ∀ x, b * ‖x‖ ^ 2 ≤ ∑ i, weight (w i, f) x := by
  classical
  obtain ⟨M,hM⟩ := hK.exists_bound_of_continuousOn
    (continuous_id.continuousOn : ContinuousOn (fun A : E →L[ℝ] E => A) K)
  let I := {v : E // Good K (σ / 2) (v, f)}
  let U := fun i : I => {x : E | 0 < weight (i.1,f) x}
  have hopen (i : I) : IsOpen (U i) := isOpen_lt continuous_const (weight_continuous _)
  have hcover : sphere (0 : E) 1 ⊆ ⋃ i, U i := by
    intro x hx
    rw [mem_sphere, dist_zero_right] at hx
    obtain ⟨w,hw,hpos⟩ := detect h hσ hM hx
    exact Set.mem_iUnion.mpr ⟨⟨w,hw⟩,hpos⟩
  obtain ⟨s,hs⟩ := (isCompact_sphere (0 : E) 1).elim_finite_subcover U hopen hcover
  have he : e ∈ sphere (0 : E) 1 := by rw [mem_sphere, dist_zero_right]; exact h.1
  have hsne : s.Nonempty := by
    obtain ⟨i,hi,_⟩ := Set.mem_iUnion₂.mp (hs he)
    exact ⟨i,hi⟩
  let W := fun x : E => ∑ i ∈ s, weight (i.1, f) x
  have hc : Continuous W := continuous_finsetSum _ (fun i _ => weight_continuous _)
  have hhom (c : ℝ) (x : E) : W (c • x) = c ^ 2 * W x := by
    simp only [W, weight_smul, Finset.mul_sum]
  have h0 : W 0 = 0 := by simp [W, weight]
  have hpos (x) (hx : x ∈ sphere (0 : E) 1) : 0 < W x := by
    obtain ⟨i,hi,hui⟩ := Set.mem_iUnion₂.mp (hs hx)
    have hpx : 0 < weight (i.1, f) x := hui
    exact hpx.trans_le (Finset.single_le_sum
      (f := fun j : I => weight (j.1,f) x) (fun j _ => weight_nonneg _ _) hi)
  obtain ⟨b,hb,hb'⟩ := quadratic_min hc hhom h0 ⟨e,he⟩ hpos
  refine ⟨b,hb,s.card,Finset.card_pos.mpr hsne,
    (fun i => (s.equivFin.symm i).val.val), fun i => (s.equivFin.symm i).val.property, ?_⟩
  intro x
  refine (hb' x).trans_eq ?_
  exact ((Finset.sum_coe_sort s (fun j : I => weight (j.1, f) x)).symm.trans
    (s.equivFin.symm.sum_comp (fun j : s => weight (j.val.val, f) x)).symm)

/-- Simultaneous contraction with a uniform positive projection lower bound.
    The positive number of columns pairs and all constants are independent of x. -/
theorem finite_frames (h : Elastic.Rank.SmallPhaseHypothesis K) :
    ∃ τ b : ℝ, 0 < τ ∧ 0 < b ∧ ∃ m : ℕ, 0 < m ∧ ∃ e f : Fin m → E,
      (∀ i, Good K τ (e i, f i)) ∧
      ∀ x, b * ‖x‖ ^ 2 ≤ ∑ i, (⟪x,e i⟫ ^ 2 + ⟪x,f i⟫ ^ 2) := by
  obtain ⟨_,hK,P,hP,σ,hσ,gap⟩ := h
  obtain ⟨e,f,hef⟩ := initial_pair hP gap
  obtain ⟨b,hb,m,hm,w,hw,hbound⟩ := select_frames hK hσ hef
  exact ⟨σ/2,b,by positivity,hb,m,hm,w,fun _ => f,hw,hbound⟩

end Elastic.Frame
