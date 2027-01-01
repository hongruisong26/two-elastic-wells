import ElasticDifference

open MeasureTheory Filter Metric
open scoped Topology NNReal
noncomputable section
namespace Elastic.Weak
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]


omit [NormedSpace ℝ E] [FiniteDimensional ℝ E] [BorelSpace E] [NormedAddCommGroup E] in
private theorem dominated {μ : Measure E} {g : ℕ → E → ℝ} {G B : E → ℝ}
    (hg : ∀ n, AEStronglyMeasurable (g n) μ)
    (hb : Integrable B μ) (bound : ∀ n x, ‖g n x‖ ≤ B x)
    (lim : ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 (G x))) :
    Integrable G μ ∧
    Tendsto (fun n => ∫ x, g n x ∂μ) atTop (𝓝 (∫ x, G x ∂μ)) := by
  constructor
  · refine hb.mono' (aestronglyMeasurable_of_tendsto_ae atTop hg lim) ?_
    filter_upwards [lim] with x hx
    exact le_of_tendsto' hx.norm (fun n => bound n x)
  · exact tendsto_integral_of_dominated_convergence B hg hb
      (fun n => Eventually.of_forall (bound n)) lim

/-- One compact neighbourhood controls every mesh. The multiplier need not
    be globally bounded, provided its majorant is continuous. -/
theorem diff_times_limit (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {u : E → ℝ} (e : E) {K : ℝ≥0} (hu : LipschitzWith K u) (hs : HasCompactSupport u)
    (du : ∀ᵐ x ∂μ, DifferentiableAt ℝ u x)
    {g : ℕ → E → ℝ} {G B : E → ℝ} (hg : ∀ n, Continuous (g n))
    (hb : Continuous B) (bd : ∀ n x, ‖g n x‖ ≤ B x)
    (lim : ∀ᵐ x ∂μ, Tendsto (fun n => g n x) atTop (𝓝 (G x))) :
    Integrable (fun x => fderiv ℝ u x e * G x) μ ∧
    Tendsto (fun n => ∫ x, diff u e (mesh n) x * g n x ∂μ) atTop
      (𝓝 (∫ x, fderiv ℝ u x e * G x ∂μ)) := by
  obtain ⟨R, hR⟩ := hs.isCompact.isBounded.subset_closedBall (0 : E)
  let s := closedBall (0 : E) (R + ‖e‖)
  let b := fun x => (K : ℝ) * ‖e‖ * B x
  have bi : Integrable (s.indicator b) μ := by
    rw [integrable_indicator_iff isClosed_closedBall.measurableSet]
    exact (ContinuousOn.integrableOn_compact (isCompact_closedBall _ _)
      (continuous_const.mul hb).continuousOn)
  apply dominated (g := fun n x => diff u e (mesh n) x * g n x)
    (fun n => ((diff_continuous hu.continuous e (mesh n)).mul (hg n)).aestronglyMeasurable) bi
  · intro n x
    by_cases hx : x ∈ s
    · rw [Set.indicator_of_mem hx, norm_mul]
      exact mul_le_mul (diff_bound hu e _ x) (bd n x) (norm_nonneg _) (by positivity)
    · rw [Set.indicator_of_notMem hx, diff_vanish hR e n hx, zero_mul, norm_zero]
  · filter_upwards [du, lim] with x hx hl
    exact (diff_tendsto hx e mesh_tendsto).mul hl

theorem cross_limit (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {u v : E → ℝ} (e f : E) {K L : ℝ≥0} (hu : LipschitzWith K u) (hv : LipschitzWith L v)
    (hs : HasCompactSupport u)
    (du : ∀ᵐ x ∂μ, DifferentiableAt ℝ u x) (dv : ∀ᵐ x ∂μ, DifferentiableAt ℝ v x) :
    Integrable (fun x => fderiv ℝ u x e * fderiv ℝ v x f) μ ∧
    Tendsto (fun n => ∫ x, diff u e (mesh n) x * diff v f (-mesh n) x ∂μ)
      atTop (𝓝 (∫ x, fderiv ℝ u x e * fderiv ℝ v x f ∂μ)) := by
  exact diff_times_limit μ e hu hs du (g := fun n => diff v f (-mesh n))
    (G := fun x => fderiv ℝ v x f) (B := fun _ => (L : ℝ) * ‖f‖)
    (fun n => diff_continuous hv.continuous f _) continuous_const
    (fun _ x => diff_bound hv f _ x)
    (dv.mono fun _ hx => diff_tendsto hx f neg_mesh_tendsto)

theorem commute_integrable (μ : Measure E) [Measure.IsAddHaarMeasure μ] (u v : E → ℝ) (e f : E)
    {K L : ℝ≥0} (hu : LipschitzWith K u) (hv : LipschitzWith L v)
    (hs : HasCompactSupport u)
    (du : ∀ᵐ x ∂μ, DifferentiableAt ℝ u x) (dv : ∀ᵐ x ∂μ, DifferentiableAt ℝ v x) :
    Integrable (fun x => fderiv ℝ u x e * fderiv ℝ v x f) μ :=
  (cross_limit μ e f hu hv hs du dv).1

theorem commute (μ : Measure E) [Measure.IsAddHaarMeasure μ] (u v : E → ℝ) (e f : E)
    {K L : ℝ≥0} (hu : LipschitzWith K u) (hv : LipschitzWith L v)
    (hs : HasCompactSupport u)
    (du : ∀ᵐ x ∂μ, DifferentiableAt ℝ u x) (dv : ∀ᵐ x ∂μ, DifferentiableAt ℝ v x) :
    (∫ x, fderiv ℝ u x e * fderiv ℝ v x f ∂μ) = ∫ x, fderiv ℝ u x f * fderiv ℝ v x e ∂μ := by
  have h := (cross_limit μ e f hu hv hs du dv).2
  have h' := (cross_limit μ f e hu hv hs du dv).2
  exact tendsto_nhds_unique h (h'.congr' (Eventually.of_forall fun n =>
    diff_commute μ hu.continuous hv.continuous hs f e (mesh n)))

/-- Both products are genuinely integrable. The left-hand product is
    controlled on the enlarged support and the right-hand one by |u|. -/
theorem parts_full (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {u v : E → ℝ} (e : E) {K L : ℝ≥0} (hu : LipschitzWith K u) (hv : LipschitzWith L v)
    (hs : HasCompactSupport u)
    (du : ∀ᵐ x ∂μ, DifferentiableAt ℝ u x) (dv : ∀ᵐ x ∂μ, DifferentiableAt ℝ v x) :
    Integrable (fun x => fderiv ℝ u x e * v x) μ ∧
    Integrable (fun x => u x * fderiv ℝ v x e) μ ∧
    (∫ x, fderiv ℝ u x e * v x ∂μ) = -(∫ x, u x * fderiv ℝ v x e ∂μ) := by
  have h₁ := diff_times_limit μ e hu hs du (g := fun _ => v) (G := v)
    (B := fun x => ‖v x‖) (fun _ => hv.continuous) hv.continuous.norm
    (fun _ _ => le_rfl) (Eventually.of_forall fun _ => tendsto_const_nhds)
  have iu : Integrable u μ := hu.continuous.integrable_of_hasCompactSupport hs
  have h₂ := dominated (μ := μ) (g := fun n x => u x * diff v e (-mesh n) x)
    (G := fun x => u x * fderiv ℝ v x e)
    (fun n => (hu.continuous.mul (diff_continuous hv.continuous e _)).aestronglyMeasurable)
    (iu.norm.mul_const ((L : ℝ) * ‖e‖))
    (fun n x => by
      rw [norm_mul]
      exact mul_le_mul_of_nonneg_left (diff_bound hv e _ _) (norm_nonneg _))
    (dv.mono fun x hx => tendsto_const_nhds.mul (diff_tendsto hx e neg_mesh_tendsto))
  refine ⟨h₁.1, h₂.1, tendsto_nhds_unique h₁.2 ?_⟩
  exact h₂.2.neg.congr' (Eventually.of_forall fun n =>
    (diff_parts μ hu.continuous hv.continuous hs e (mesh n)).symm)

theorem parts_integrable (μ : Measure E) [Measure.IsAddHaarMeasure μ] (u v : E → ℝ) (e : E)
    {K L : ℝ≥0} (hu : LipschitzWith K u) (hv : LipschitzWith L v)
    (hs : HasCompactSupport u)
    (du : ∀ᵐ x ∂μ, DifferentiableAt ℝ u x) (dv : ∀ᵐ x ∂μ, DifferentiableAt ℝ v x) :
    Integrable (fun x => fderiv ℝ u x e * v x) μ :=
  (parts_full μ e hu hv hs du dv).1

theorem parts_right_integrable (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (u v : E → ℝ) (e : E) {K L : ℝ≥0} (hu : LipschitzWith K u) (hv : LipschitzWith L v)
    (hs : HasCompactSupport u)
    (du : ∀ᵐ x ∂μ, DifferentiableAt ℝ u x) (dv : ∀ᵐ x ∂μ, DifferentiableAt ℝ v x) :
    Integrable (fun x => u x * fderiv ℝ v x e) μ :=
  (parts_full μ e hu hv hs du dv).2.1

theorem parts (μ : Measure E) [Measure.IsAddHaarMeasure μ] (u v : E → ℝ) (e : E)
    {K L : ℝ≥0} (hu : LipschitzWith K u) (hv : LipschitzWith L v)
    (hs : HasCompactSupport u)
    (du : ∀ᵐ x ∂μ, DifferentiableAt ℝ u x) (dv : ∀ᵐ x ∂μ, DifferentiableAt ℝ v x) :
    (∫ x, fderiv ℝ u x e * v x ∂μ) = -(∫ x, u x * fderiv ℝ v x e ∂μ) :=
  (parts_full μ e hu hv hs du dv).2.2

end Elastic.Weak
