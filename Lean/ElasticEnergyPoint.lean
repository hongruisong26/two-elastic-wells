import ElasticIntegral

open MeasureTheory Metric Filter Set Elastic.Rank Module
open scoped RealInnerProductSpace NNReal ENNReal
noncomputable section
namespace Elastic.Radial

variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  (J : (E →L[ℝ] E) →L[ℝ] Z)

/-- Distance to the rotation orbit, in the same metric used by both labels. -/
def rotError (F : E →L[ℝ] E) := infDist (J F) (J '' SO E)

/-- The extra cost on the contracting phase is bounded directly from the
    gradient bound. On the other phase there is no loss. -/
theorem rotation_comparison (K : Set (E →L[ℝ] E)) (C : ℝ≥0)
    (F : E →L[ℝ] E) (hF : ‖F‖ ≤ C) :
    rotError J F ≤ ‖J‖ * ((C:ℝ) + 1) * phase J K F + error J K F := by
  have hn : 0 ≤ error J K F := infDist_nonneg
  unfold phase
  split
  next h =>
    rw [mul_one]
    obtain ⟨R,hR⟩ := (Elastic.Sign.SO_nonempty : (SO E).Nonempty)
    have hr : ‖R‖ ≤ 1 := by
      apply R.opNorm_le_bound zero_le_one
      intro x
      rw [hR.2, one_mul]
    refine (infDist_le_dist_of_mem (mem_image_of_mem J hR)).trans ?_
    rw [dist_eq_norm, ← map_sub]
    exact (J.le_opNorm _).trans ((mul_le_mul_of_nonneg_left
      ((norm_sub_le F R).trans (add_le_add hF hr)) (norm_nonneg J)).trans
        (le_add_of_nonneg_right hn))
  next h =>
    rw [mul_zero, zero_add]
    have hu := (Elastic.Sign.SO_nonempty.mono (subset_union_left (t := K))).image J
    refine (le_infDist hu).mpr ?_
    rintro _ ⟨A,hA,rfl⟩
    rcases hA with hA | hA
    · exact infDist_le_dist_of_mem (mem_image_of_mem J hA)
    · exact (le_of_not_ge h).trans (infDist_le_dist_of_mem (mem_image_of_mem J hA))

/-- Pointwise scalar identity. No bound on the selected rotation's distance
    to a nearest rotation is needed. -/
theorem diagonal_identity {Q F : E →L[ℝ] E} {e : E} (hq : Q ∈ SO E) (he : ‖e‖ = 1) :
    2 * (1 - ⟪Q e, F e⟫) = ‖Q e - F e‖ ^ 2 + (1 - ‖F e‖ ^ 2) := by
  rw [norm_sub_sq_real, hq.2, he]
  ring

variable [FiniteDimensional ℝ E]

theorem distortion_bound (dom : ∀ G, ‖G‖ ≤ ‖J G‖)
    {F : E →L[ℝ] E} {C : ℝ≥0} (hF : ‖F‖ ≤ C) {e : E} (he : ‖e‖ = 1) :
    |1 - ‖F e‖ ^ 2| ≤ ((C:ℝ) + 1) * rotError J F := by
  obtain ⟨_,⟨R,hR,rfl⟩,hD⟩ := (compact_SO.image J.continuous).exists_infDist_eq_dist
    (Elastic.Sign.SO_nonempty.image J) (J F)
  have h1 : ‖F e‖ ≤ C := (F.le_of_opNorm_le hF _).trans_eq (by rw [he, mul_one])
  have h2 : |1 - ‖F e‖| ≤ rotError J F := by
    have hN := abs_norm_sub_norm_le (F e) (R e)
    rw [hR.2, he, abs_sub_comm] at hN
    refine hN.trans ?_
    unfold rotError
    rw [hD, dist_eq_norm, ← map_sub]
    exact (show ‖F e - R e‖ ≤ ‖F - R‖ from
      ((F-R).le_opNorm e).trans_eq (by rw [he, mul_one])).trans (dom _)
  rw [show 1 - ‖F e‖ ^ 2 = (‖F e‖ + 1) * (1 - ‖F e‖) by ring, abs_mul,
    abs_of_pos (by positivity : 0 < ‖F e‖ + 1)]
  exact mul_le_mul (by linarith) h2 (abs_nonneg _) (by positivity)

theorem diagonal_bound (dom : ∀ G, ‖G‖ ≤ ‖J G‖)
    {Q F : E →L[ℝ] E} {C : ℝ≥0} (hq : Q ∈ SO E)
    (hF : ‖F‖ ≤ C) {e : E} (he : ‖e‖ = 1) :
    2 * |1 - ⟪Q e,F e⟫| ≤ ‖Q-F‖ ^ 2 + ((C:ℝ)+1) * rotError J F := by
  have h1 : ‖Q e - F e‖ ≤ ‖Q - F‖ := ((Q-F).le_opNorm e).trans_eq (by rw [he,mul_one])
  rw [← abs_of_pos (by norm_num : (0:ℝ) < 2), ← abs_mul, diagonal_identity hq he]
  refine (abs_add_le _ _).trans ?_
  rw [abs_of_nonneg (sq_nonneg _)]
  exact add_le_add (pow_le_pow_left₀ (norm_nonneg _) h1 2) (distortion_bound J dom hF he)

end Elastic.Radial
