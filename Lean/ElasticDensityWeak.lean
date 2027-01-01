import ElasticDensityKernel

/-! The gradient identity is local. We use the weak formula only when the
whole closed support of the translated test lies inside the open ball. -/
noncomputable section
namespace Elastic.Density.Kernel
open MeasureTheory Metric Module Filter Set ContinuousLinearMap
open scoped Topology ENNReal NNReal ContDiff Convolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {s : ℝ} {U : Set E} {f : E → E} {G : E → E →L[ℝ] E}

private theorem field_eval (b : Kernel E s) (hU : MeasurableSet U)
    (hg : IntegrableOn G U) (x v : E) :
    b.op (U.indicator G) x v = ∫ y in U, b.φ (x-y) • G y v := by
  have hi : Integrable (fun y => b.φ (x-y) • U.indicator G y) :=
    (b.exists_at (hg.integrable_indicator hU) x).integrable_swap
  rw [op, convolution_lsmul_swap, ContinuousLinearMap.integral_apply hi,
    ← integral_indicator hU]
  apply integral_congr_ae
  filter_upwards with y
  by_cases h : y ∈ U
  · simp only [indicator_of_mem h, smul_apply]
  · simp only [indicator_of_notMem h, smul_zero, zero_apply]

private theorem deriv_eval (b : Kernel E s) (hU : MeasurableSet U)
    (hf : IntegrableOn f U) (x v : E) :
    fderiv ℝ (b.op (U.indicator f)) x v =
      ∫ y in U, fderiv ℝ b.φ (x-y) v • f y := by
  let L : E →L[ℝ] ℝ →L[ℝ] E := (lsmul ℝ ℝ).flip
  have ht : LocallyIntegrable (U.indicator f) volume :=
    (hf.integrable_indicator hU).locallyIntegrable
  have hd := b.compact.hasFDerivAt_convolution_right L ht
    (b.smooth.of_le (by simp)) x
  have he : b.op (U.indicator f) = U.indicator f ⋆[L, volume] b.φ :=
    (convolution_flip (lsmul ℝ ℝ)).symm
  rw [he, hd.fderiv, convolution_precompR_apply L ht (b.compact.fderiv ℝ)
    (b.smooth.continuous_fderiv (by simp)), convolution_def, ← integral_indicator hU]
  apply integral_congr_ae
  filter_upwards with y
  exact (indicator_smul_apply U (fun z => fderiv ℝ b.φ (x-z) v) f y).symm

private theorem test_deriv (b : Kernel E s) (x y v : E) :
    fderiv ℝ (fun z => b.φ (x-z)) y v = -fderiv ℝ b.φ (x-y) v := by
  have h := ((b.smooth.differentiable (by simp)) (x-y)).hasFDerivAt.comp y
    ((hasFDerivAt_id (𝕜 := ℝ) y).const_sub x)
  change fderiv ℝ (b.φ ∘ HSub.hSub x) y v = _
  rw [h.fderiv]
  simp

theorem weak_derivative (b : Kernel E s) (hU : MeasurableSet U)
    (hf : IntegrableOn f U) (hg : IntegrableOn G U)
    (hw : Elastic.Sobolev.HasWeakGradient U f G)
    {x : E} (inside : closedBall x s ⊆ U) :
    HasFDerivAt (b.op (U.indicator f)) (b.op (U.indicator G) x) x := by
  have hd : DifferentiableAt ℝ (b.op (U.indicator f)) x :=
    (b.compact.hasFDerivAt_convolution_left (lsmul ℝ ℝ)
      (b.smooth.of_le (by simp)) (hf.integrable_indicator hU).locallyIntegrable x).differentiableAt
  let ψ := fun y : E => b.φ (x-y)
  have hψ : ContDiff ℝ ∞ ψ := b.smooth.comp (contDiff_const.sub contDiff_id)
  have hs : tsupport ψ ⊆ closedBall x s := by
    intro y hy
    have hi : x-y ∈ tsupport b.φ :=
      tsupport_comp_subset_preimage b.φ (show Continuous (fun z => x-z) by fun_prop) hy
    rw [mem_closedBall, dist_comm, dist_eq_norm]
    simpa only [mem_closedBall, dist_zero_right] using b.closed_support hi
  have hc : HasCompactSupport ψ :=
    (isCompact_closedBall _ _).of_isClosed_subset (isClosed_tsupport _) hs
  have he : fderiv ℝ (b.op (U.indicator f)) x = b.op (U.indicator G) x := by
    ext v
    rw [b.deriv_eval hU hf, b.field_eval hU hg]
    have h := (hw v ψ hψ hc (hs.trans inside)).2.2
    simp only [ψ, b.test_deriv, neg_smul, integral_neg, neg_neg] at h
    exact h.symm
  rw [← he]
  exact hd.hasFDerivAt

end Elastic.Density.Kernel
