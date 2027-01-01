import ElasticEndBound

open MeasureTheory Metric Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
namespace Elastic.Endpoint
variable {n : ℕ}
local notation "X" => Fin (n+2) → ℝ
variable {ψ : ℝ → ℝ}

variable (n) in
/-- The transition sequence is uniformly bounded in the integral of the
    sup-norm operator norm, without any monotonicity assumption on ψ. -/
theorem layer_l1_sequence (h : ContDiff ℝ 1 ψ) (hb : ∀ t, ψ t ∈ Icc (0:ℝ) 1)
    (hl : ∀ t, t ≤ -1 → ψ t = 0) (hr : ∀ t, 1 ≤ t → ψ t = 1) :
    ∃ C : ℝ, 0 < C ∧ ∀ j : ℕ,
      IntegrableOn (fderiv ℝ (layer ψ ((j:ℝ)+1))) (strip n 1) ∧
      (∫ x in strip n 1, ‖fderiv ℝ (layer ψ ((j:ℝ)+1)) x‖) ≤ C := by
  have hp : 0 ≤ ∫ t in Ioo (-1:ℝ) 1, |deriv ψ t| := integral_nonneg fun _ => abs_nonneg _
  refine ⟨(4 + ∫ t in Ioo (-1:ℝ) 1, |deriv ψ t|)*2^n,by positivity,?_⟩
  intro j
  exact ⟨layer_integrable h _,layer_l1 n h hb hl hr (le_add_of_nonneg_left (by positivity))⟩

variable (n) in
/-- The exceptional hyperplane is null for product volume on the whole
    space, so the conclusion also restricts to any strip. -/
theorem layer_ae_eventual (h : ContDiff ℝ 1 ψ)
    (hl : ∀ t, t ≤ -1 → ψ t = 0) (hr : ∀ t, 1 ≤ t → ψ t = 1) :
    ∀ᵐ x : X ∂volume, ∀ᶠ j : ℕ in atTop,
      fderiv ℝ (layer ψ ((j:ℝ)+1)) x =
        if x 0 < 0 then ContinuousLinearMap.id ℝ (X)
        else (1/2:ℝ) • ContinuousLinearMap.id ℝ (X) := by
  have hx : ∀ᵐ x : X ∂volume, x 0 ≠ 0 := by
    rw [volume_pi]
    exact Measure.ae_eval_ne _ 0 0
  exact hx.mono (fun _ hne => layer_eventual h hl hr hne)

variable (n) in
theorem layer_ae_limit (h : ContDiff ℝ 1 ψ)
    (hl : ∀ t, t ≤ -1 → ψ t = 0) (hr : ∀ t, 1 ≤ t → ψ t = 1) :
    ∀ᵐ x : X ∂volume.restrict (strip n 1), Tendsto
      (fun j : ℕ => fderiv ℝ (layer ψ ((j:ℝ)+1)) x) atTop
      (𝓝 (if x 0 < 0 then ContinuousLinearMap.id ℝ (X)
        else (1/2:ℝ) • ContinuousLinearMap.id ℝ (X))) := by
  apply ae_restrict_of_ae
  filter_upwards [layer_ae_eventual n h hl hr] with x hx
  exact tendsto_const_nhds.congr' (hx.mono fun _ e => e.symm)

end Elastic.Endpoint
