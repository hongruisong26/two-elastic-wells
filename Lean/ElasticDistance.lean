import ElasticSmall
import ElasticSelect
import ElasticFrob

open MeasureTheory Metric Filter Set Elastic.Rank
open scoped NNReal ENNReal
noncomputable section
namespace Elastic.Radial
variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  (J : (E →L[ℝ] E) →L[ℝ] Z) (K : Set (E →L[ℝ] E))

/-- The comparison and the distance use the same norm, with ties going to K. -/
def phase (F : E →L[ℝ] E) : ℝ :=
  if infDist (J F) (J '' K) ≤ infDist (J F) (J '' SO E) then 1 else 0

def error (F : E →L[ℝ] E) : ℝ := infDist (J F) (J '' (SO E ∪ K))

theorem phase_mem (F : E →L[ℝ] E) : phase J K F ∈ Icc (0:ℝ) 1 := by
  unfold phase
  split <;> simp

theorem error_bound (F R : E →L[ℝ] E) (hr : R ∈ SO E) :
    error J K F ≤ ‖J‖ * (‖F‖ + ‖R‖) := by
  apply (infDist_le_dist_of_mem (x := J F) (mem_image_of_mem J
    (show R ∈ SO E ∪ K from Or.inl hr))).trans
  rw [dist_eq_norm, ← map_sub]
  exact (J.le_opNorm _).trans (mul_le_mul_of_nonneg_left (norm_sub_le ..) (norm_nonneg _))

variable {K} [FiniteDimensional ℝ E]

theorem assigned_image (dom : ∀ F, ‖F‖ ≤ ‖J F‖) (hk : SmallPhaseHypothesis K)
    {L : ℝ} (hL : ∀ A ∈ SO E ∪ K, ‖A‖ ≤ L) (F : E →L[ℝ] E) (hf : ‖F‖ ≤ L) :
    Assigned K F (phase J K F) (error J K F) L := by
  have hu := (hk.1.mono (subset_union_right (s := SO E))).image J
  have use (A : E →L[ℝ] E) : ‖F-A‖ ≤ dist (J F) (J A) := by
    rw [dist_eq_norm, ← map_sub]
    exact dom _
  refine ⟨hf,?_⟩
  by_cases h : infDist (J F) (J '' K) ≤ infDist (J F) (J '' SO E)
  · obtain ⟨_,⟨A,ha,rfl⟩,hd⟩ := (hk.2.1.image J.continuous).exists_infDist_eq_dist
      (hk.1.image J) (J F)
    refine ⟨A,Or.inr ⟨ha,by simp [phase,h]⟩,(use A).trans ?_,hL A (Or.inr ha)⟩
    rw [← hd]
    apply (le_infDist hu).mpr
    rintro _ ⟨a,hA,rfl⟩
    rcases hA with hh | hh
    · exact h.trans (infDist_le_dist_of_mem (mem_image_of_mem J hh))
    · exact infDist_le_dist_of_mem (mem_image_of_mem J hh)
  · obtain ⟨_,⟨A,ha,rfl⟩,hd⟩ := (compact_SO.image J.continuous).exists_infDist_eq_dist
      (Elastic.Sign.SO_nonempty.image J) (J F)
    refine ⟨A,Or.inl ⟨ha,by simp [phase,h]⟩,(use A).trans ?_,hL A (Or.inl ha)⟩
    rw [← hd]
    apply (le_infDist hu).mpr
    rintro _ ⟨a,hA,rfl⟩
    rcases hA with hh | hh
    · exact infDist_le_dist_of_mem (mem_image_of_mem J hh)
    · exact (le_of_not_ge h).trans (infDist_le_dist_of_mem (mem_image_of_mem J hh))

variable [MeasurableSpace E] {ν : Measure E} [IsFiniteMeasure ν] {G : E → E →L[ℝ] E}

omit [FiniteDimensional ℝ E] in
theorem phase_integrable (K : Set (E →L[ℝ] E)) (hi : Integrable G ν) :
    Integrable (fun x => phase J K (G x)) ν := by
  have H (U : Set (E →L[ℝ] E)) :=
    ((continuous_infDist_pt (J '' U)).comp_aestronglyMeasurable
      (J.integrable_comp hi).aestronglyMeasurable).aemeasurable
  have hm := nullMeasurableSet_le (H K) (H (SO E))
  exact (integrable_const (1:ℝ)).indicator₀ hm

omit [FiniteDimensional ℝ E] in
theorem error_integrable (K : Set (E →L[ℝ] E)) (hi : Integrable G ν) :
    Integrable (fun x => error J K (G x)) ν :=
  Elastic.Bridge.distance_integrable (J.integrable_comp hi)
    ((Elastic.Sign.SO_nonempty.mono subset_union_left).image J)

variable [BorelSpace E]
theorem derivative_integrable {C : ℝ≥0} {v : E → E} (h : LipschitzWith C v) :
    Integrable (fderiv ℝ v) ν := by
  let _ := FiniteDimensional.completeSpace ℝ E
  exact (integrable_const (C : ℝ)).mono' (measurable_fderiv ℝ v).aestronglyMeasurable
    (Eventually.of_forall fun _ => norm_fderiv_le_of_lipschitz ℝ h)

end Elastic.Radial
end
