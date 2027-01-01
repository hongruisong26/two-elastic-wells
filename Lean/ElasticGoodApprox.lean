import ElasticGoodSmooth

/-! Passage to the limit from smooth maps by W¹,¹ approximation. -/
open MeasureTheory Metric Module Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Elastic.Good

section Approximation
variable {X V W : Type*} [MeasurableSpace X] {μ : Measure X} {U B : Set X}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W]

private theorem mean_error {f k : X → V} (hu : μ U ≠ ∞) (hs : U ⊆ B)
    (hf : IntegrableOn f B μ) (hk : IntegrableOn k B μ) :
    (∫ z in U, ‖f z - (⨍ y in U, f y ∂μ)‖ ∂μ) ≤
      (∫ z in U, ‖k z - (⨍ y in U, k y ∂μ)‖ ∂μ) + 2 * (∫ z in B, ‖f z - k z‖ ∂μ) := by
  let c := ⨍ y in U, f y ∂μ
  let b := ⨍ y in U, k y ∂μ
  have ifu := hf.mono_set hs
  have iku := hk.mono_set hs
  have ic : IntegrableOn (fun _ => c) U μ := integrableOn_const hu
  have ib : IntegrableOn (fun _ => b) U μ := integrableOn_const hu
  have ie : IntegrableOn (fun _ : X => ‖c - b‖) U μ := integrableOn_const hu
  have step : μ.real U * ‖c - b‖ ≤ ∫ z in U, ‖f z - k z‖ ∂μ := by
    have h := mean_comparison (Subset.rfl : U ⊆ U) hu (ifu.sub iku) 0
    simpa only [setAverage_sub ifu iku, dist_zero_right, sub_zero, c, b] using! h
  have i₁ : IntegrableOn (fun z => ‖f z - k z‖) U μ := (ifu.sub iku).norm
  have i₂ : IntegrableOn (fun z => ‖k z - b‖) U μ := (iku.sub ib).norm
  have i₃ : IntegrableOn (fun z => ‖f z - k z‖ + ‖k z - b‖) U μ := i₁.add i₂
  have broader : (∫ z in U, ‖f z - k z‖ ∂μ) ≤ (∫ z in B, ‖f z - k z‖ ∂μ) :=
    setIntegral_mono_set (hf.sub hk).norm (Eventually.of_forall fun _ => norm_nonneg _)
      (Eventually.of_forall fun _ hx => hs hx)
  calc
    _ ≤ ∫ z in U, ‖f z - k z‖ + ‖k z - b‖ + ‖c - b‖ ∂μ := by
      apply integral_mono (ifu.sub ic).norm (((ifu.sub iku).norm.add (iku.sub ib).norm).add ie)
      intro z
      rw [norm_sub_rev c b]
      simpa only [dist_eq_norm] using! (dist_triangle (f z) b c).trans
        (add_le_add (dist_triangle (f z) (k z) b) le_rfl)
    _ ≤ _ := by
      rw [integral_add i₃ ie, integral_add i₁ i₂, setIntegral_const, smul_eq_mul]
      dsimp [c, b] at *
      linarith

private theorem norm_error {G H : X → W} (hs : U ⊆ B)
    (hi : IntegrableOn G B μ) (hj : IntegrableOn H B μ) :
    (∫ z in U, ‖H z‖ ∂μ) ≤ (∫ z in U, ‖G z‖ ∂μ) + (∫ z in B, ‖G z - H z‖ ∂μ) := by
  have he : IntegrableOn (fun z => ‖G z - H z‖) B μ := (hi.sub hj).norm
  have hg : IntegrableOn (fun z => ‖G z‖) B μ := hi.norm
  calc
    _ ≤ ∫ z in U, ‖G z‖ + ‖G z - H z‖ ∂μ := by
      apply integral_mono (hj.mono_set hs).norm ((hg.mono_set hs).add (he.mono_set hs))
      intro z
      change ‖H z‖ ≤ ‖G z‖ + ‖G z - H z‖
      simpa only [dist_eq_norm, zero_sub, norm_neg] using dist_triangle (0:W) (G z) (H z)
    _ ≤ _ := by
      rw [integral_add (hg.mono_set hs) (he.mono_set hs)]
      exact add_le_add le_rfl (setIntegral_mono_set he
        (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun _ hx => hs hx))
end Approximation

variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [NormedAddCommGroup W]

/-- Smooth approximation input. W may be the matrices with Frobenius norm.
One needs only domination of the directional derivative by the field norm. -/
structure SmoothApprox (μ : Measure E) (f : E → V) (G : E → W) where
  k : ℕ → E → V
  H : ℕ → E → W
  D : ℕ → E → E →L[ℝ] V
  ck : ∀ j, Continuous (k j)
  cH : ∀ j, Continuous (H j)
  cD : ∀ j, Continuous (D j)
  hd : ∀ j, ∀ x ∈ ball (0:E) 1, HasFDerivAt (k j) (D j x) x
  hb : ∀ j, ∀ x ∈ ball (0:E) 1, ∀ u : E, ‖D j x u‖ ≤ ‖u‖ * ‖H j x‖
  tk : Tendsto (fun j => ∫ x in ball (0:E) 1, ‖f x - k j x‖ ∂μ) atTop (𝓝 0)
  tH : Tendsto (fun j => ∫ x in ball (0:E) 1, ‖G x - H j x‖ ∂μ) atTop (𝓝 0)

theorem SmoothApprox.poincare [CompleteSpace V] {f : E → V} {G : E → W}
    (a : SmoothApprox μ f G) (hf : IntegrableOn f (ball (0:E) 1) μ)
    (hG : IntegrableOn G (ball (0:E) 1) μ) :
    Poincare μ f (fun z => ‖G z‖) (2 * 2 ^ finrank ℝ E) := by
  intro x hx r hr hr'
  let C := 2 * 2 ^ finrank ℝ E * r
  let I := ∫ z in clip x r, ‖G z‖ ∂μ
  have ht := ((a.tH.const_add I).const_mul C).add (a.tk.const_mul 2)
  rw [add_zero, mul_zero, add_zero] at ht
  apply ge_of_tendsto ht
  filter_upwards with j
  have ik : IntegrableOn (a.k j) (ball (0:E) 1) μ :=
    ((a.ck j).continuousOn.integrableOn_compact
      (isCompact_closedBall (0:E) 1)).mono_set ball_subset_closedBall
  have iH : IntegrableOn (a.H j) (ball (0:E) 1) μ :=
    ((a.cH j).continuousOn.integrableOn_compact
      (isCompact_closedBall (0:E) 1)).mono_set ball_subset_closedBall
  have hline := smooth_lines (μ := μ) (a.cD j) (a.cH j) (a.hd j) (a.hb j)
  have hp := poincare_of_lines ik (a.cH j).norm.measurable iH.norm
    (fun _ => norm_nonneg _) hline x hx r hr hr'
  have hs : clip x r ⊆ ball (0:E) 1 := inter_subset_right
  exact (mean_error (clip_finite μ x r) hs hf ik).trans (add_le_add (hp.trans
    (mul_le_mul_of_nonneg_left (norm_error hs hG iH) (by positivity))) le_rfl)

end Elastic.Good
