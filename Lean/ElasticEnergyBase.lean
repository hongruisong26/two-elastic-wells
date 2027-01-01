import ElasticEnergyPoint

open MeasureTheory Metric Filter Set Elastic.Rank Module
open scoped RealInnerProductSpace NNReal ENNReal
noncomputable section
namespace Elastic.Radial

variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]
  (J : (E →L[ℝ] E) →L[ℝ] Z)
local notation "B" => ball (0:E) 1

/-- The two scalar bounds needed from the single-well argument. There are
    no conditions involving K, the projected traces, or integrability. -/
def WeakSingleWell : Prop :=
  ∀ C : ℝ≥0, ∃ P γ : ℝ, 0 < P ∧ 0 < γ ∧
    ∀ v : E → E, LipschitzWith C v →
      ∃ (y : E → E) (Q : E →L[ℝ] E) (D : ℝ≥0), LipschitzWith D y ∧
        (∀ᵐ x ∂μ.restrict B, fderiv ℝ y x = fderiv ℝ v x) ∧ Q ∈ SO E ∧
        (∫ x in B, ‖Q x - y x‖ ^ 2 ∂μ) ≤
          P * (∫ x in B, rotError J (fderiv ℝ v x) ∂μ) ^ (1 + 2*γ) ∧
        (∫ x in B, ‖Q - fderiv ℝ y x‖ ^ 2 ∂μ) ≤
          P * (∫ x in B, rotError J (fderiv ℝ v x) ∂μ)

variable {C D : ℝ≥0} {v y : E → E} {Q : E →L[ℝ] E}

private theorem rotation_integrable (hv : LipschitzWith C v) :
    IntegrableOn (fun x => rotError J (fderiv ℝ v x)) B μ := by
  let _ : IsFiniteMeasure (μ.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hi : Integrable (fderiv ℝ v) (μ.restrict B) := derivative_integrable hv
  exact Elastic.Bridge.distance_integrable (J.integrable_comp hi)
    (Elastic.Sign.SO_nonempty.image J)

theorem rotation_integral_bound (K : Set (E →L[ℝ] E)) (hv : LipschitzWith C v) :
    (∫ x in B, rotError J (fderiv ℝ v x) ∂μ) ≤
      (‖J‖ * ((C:ℝ)+1) + 1) *
        ((∫ x in B, phase J K (fderiv ℝ v x) ∂μ) +
          ∫ x in B, error J K (fderiv ℝ v x) ∂μ) := by
  let _ : IsFiniteMeasure (μ.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hi : Integrable (fderiv ℝ v) (μ.restrict B) := derivative_integrable hv
  have ip := phase_integrable J K hi
  have ie := error_integrable J K hi
  have hp : 0 ≤ ∫ x in B, phase J K (fderiv ℝ v x) ∂μ :=
    integral_nonneg fun x => (phase_mem J K _).1
  have he : 0 ≤ ∫ x in B, error J K (fderiv ℝ v x) ∂μ :=
    integral_nonneg fun _ => infDist_nonneg
  have h : (∫ x in B, rotError J (fderiv ℝ v x) ∂μ) ≤
      ∫ x in B, ‖J‖ * ((C:ℝ)+1) * phase J K (fderiv ℝ v x) + error J K (fderiv ℝ v x) ∂μ := by
    apply integral_mono (rotation_integrable μ J hv)
    · exact (ip.const_mul _).add ie
    · intro x
      exact rotation_comparison J K C _ (norm_fderiv_le_of_lipschitz ℝ hv)
  rw [integral_add (ip.const_mul _) ie, integral_const_mul] at h
  linarith only [h,hp,mul_nonneg (show 0 ≤ ‖J‖ * ((C:ℝ)+1) by positivity) he]

theorem energy_disp_integrable (hy : LipschitzWith D y) (Q : E →L[ℝ] E) :
    IntegrableOn (fun x => ‖Q x - y x‖ ^ 2) B μ :=
  (((Q.continuous.sub hy.continuous).norm.pow 2).continuousOn.integrableOn_compact
    (isCompact_closedBall (0:E) 1)).mono_set ball_subset_closedBall

theorem energy_grad_integrable (hy : LipschitzWith D y) (Q : E →L[ℝ] E) :
    IntegrableOn (fun x => ‖Q - fderiv ℝ y x‖ ^ 2) B μ := by
  let _ : IsFiniteMeasure (μ.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hm : Measurable (fun x => ‖Q - fderiv ℝ y x‖ ^ 2) := by fun_prop
  apply (integrable_const ((‖Q‖ + D) ^ 2)).mono_nonneg hm.aestronglyMeasurable
    (Eventually.of_forall fun x => sq_nonneg _)
  filter_upwards with x
  exact pow_le_pow_left₀ (norm_nonneg _) ((norm_sub_le _ _).trans
    (add_le_add le_rfl (norm_fderiv_le_of_lipschitz ℝ hy))) 2

theorem integrated_diagonal (dom : ∀ G, ‖G‖ ≤ ‖J G‖)
    (hv : LipschitzWith C v) (hy : LipschitzWith D y)
    (heq : ∀ᵐ x ∂μ.restrict B, fderiv ℝ y x = fderiv ℝ v x)
    (hq : Q ∈ SO E) (e : E) (he : ‖e‖ = 1) :
    IntegrableOn (diagErr Q y e) B μ ∧
    2 * (∫ x in B, diagErr Q y e x ∂μ) ≤
      (∫ x in B, ‖Q - fderiv ℝ y x‖ ^ 2 ∂μ) +
        ((C:ℝ)+1) * ∫ x in B, rotError J (fderiv ℝ v x) ∂μ := by
  have ig := energy_grad_integrable μ hy Q
  have ir := (rotation_integrable μ J hv).const_mul ((C:ℝ)+1)
  have hm : Measurable (diagErr Q y e) := by unfold diagErr; fun_prop
  have bd : ∀ᵐ x ∂μ.restrict B, 2 * diagErr Q y e x ≤
      ‖Q - fderiv ℝ y x‖ ^ 2 + ((C:ℝ)+1) * rotError J (fderiv ℝ v x) := by
    filter_upwards [heq] with x hx
    rw [diagErr, hx]
    exact diagonal_bound J dom hq (norm_fderiv_le_of_lipschitz ℝ hv) he
  have id' : IntegrableOn (diagErr Q y e) B μ := by
    apply (ig.add ir).mono_nonneg hm.aestronglyMeasurable
      (Eventually.of_forall fun x => abs_nonneg _)
    filter_upwards [bd] with x hx
    exact (le_mul_of_one_le_left (abs_nonneg _) (by norm_num : (1:ℝ) ≤ 2)).trans hx
  refine ⟨id', ?_⟩
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add ig ir]
  exact integral_mono_ae (id'.const_mul _) (ig.add ir) bd
end Elastic.Radial
