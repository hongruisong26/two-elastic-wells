import ElasticRigid

open MeasureTheory Metric Filter Set Module Elastic.Rank Elastic.Good Elastic.Radial
open scoped Topology ENNReal NNReal
noncomputable section
namespace Elastic.Rigid
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

local notation "B" => ball (0:E) 1
local notation "Iop" => ContinuousLinearMap.id ℝ (E →L[ℝ] E)

variable {Z W : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [NormedAddCommGroup W] [NormedSpace ℝ W]
  (J : (E →L[ℝ] E) →L[ℝ] Z) (J' : (E →L[ℝ] E) →L[ℝ] W)

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem error_compare {T : ℝ} (hle : ∀ G, ‖J G‖ ≤ T * ‖J' G‖) (F : E →L[ℝ] E) :
    rotError J F ≤ T * rotError J' F := by
  obtain ⟨_,⟨R,hR,rfl⟩,hd⟩ := (compact_SO.image J'.continuous).exists_infDist_eq_dist
    (Elastic.Sign.SO_nonempty.image J') (J' F)
  refine (infDist_le_dist_of_mem (mem_image_of_mem J hR)).trans ?_
  unfold rotError
  rw [hd,dist_eq_norm,dist_eq_norm,← map_sub,← map_sub]
  exact hle _

omit [Nontrivial E] in
theorem weak_compare {T : ℝ} (hT : 0 < T) (hle : ∀ G, ‖J G‖ ≤ T * ‖J' G‖)
    (hs : WeakSingleWell μ J) : WeakSingleWell μ J' := by
  let _ : IsFiniteMeasure (μ.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  intro C
  obtain ⟨P,γ,hP,hγ,H⟩ := hs C
  let M := max (P * T ^ (1+2*γ)) (P * T)
  have hM : 0 < M := lt_of_lt_of_le (show 0 < P*T by positivity) (le_max_right _ _)
  refine ⟨M,γ,hM,hγ,?_⟩
  intro v hv
  obtain ⟨y,Q,D,hy,he,hQ,hu,hg⟩ := H v hv
  have ig : Integrable (fderiv ℝ v) (μ.restrict B) := derivative_integrable hv
  have i : Integrable (fun x => rotError J (fderiv ℝ v x)) (μ.restrict B) :=
    Elastic.Bridge.distance_integrable (J.integrable_comp ig)
      (Elastic.Sign.SO_nonempty.image J)
  have i' : Integrable (fun x => rotError J' (fderiv ℝ v x)) (μ.restrict B) :=
    Elastic.Bridge.distance_integrable (J'.integrable_comp ig)
      (Elastic.Sign.SO_nonempty.image J')
  let d := ∫ x in B, rotError J (fderiv ℝ v x) ∂μ
  let d' := ∫ x in B, rotError J' (fderiv ℝ v x) ∂μ
  have hd : d ≤ T * d' := by
    unfold d d'
    rw [← integral_const_mul]
    exact integral_mono i (i'.const_mul T) (fun x => error_compare J J' hle _)
  have hd₀ : 0 ≤ d := integral_nonneg fun _ => infDist_nonneg
  have hd'₀ : 0 ≤ d' := integral_nonneg fun _ => infDist_nonneg
  refine ⟨y,Q,D,hy,he,hQ,hu.trans ?_,hg.trans ?_⟩
  · calc
      P * d ^ (1 + 2*γ) ≤ P * (T * d') ^ (1 + 2*γ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hd₀ hd (by positivity)) hP.le
      _ = P * T ^ (1 + 2*γ) * d' ^ (1 + 2*γ) := by
        rw [Real.mul_rpow hT.le hd'₀, mul_assoc]
      _ ≤ M * d' ^ (1 + 2*γ) := mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)
  · calc
      P * d ≤ P * (T * d') := mul_le_mul_of_nonneg_left hd hP.le
      _ = P * T * d' := (mul_assoc _ _ _).symm
      _ ≤ M * d' := mul_le_mul_of_nonneg_right (le_max_right _ _) hd'₀

omit [Nontrivial E] in
/-- Reuse the Frobenius input of Proposition 5, or any other encoding. -/
theorem weak_id (hs : WeakSingleWell μ J) : WeakSingleWell μ Iop := by
  apply weak_compare μ J Iop (T := ‖J‖+1) (by positivity) _ hs
  intro F
  exact (J.le_opNorm F).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg F))

omit [Nontrivial E] in
theorem weak_iff_id (dom : ∀ G, ‖G‖ ≤ ‖J G‖) :
    WeakSingleWell μ J ↔ WeakSingleWell μ Iop := by
  refine ⟨weak_id μ J,weak_compare μ Iop J zero_lt_one ?_⟩
  intro F
  rw [one_mul]
  exact dom F

end Elastic.Rigid
