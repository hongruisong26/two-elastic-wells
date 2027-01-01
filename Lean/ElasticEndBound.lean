import ElasticEndDerivative

open MeasureTheory Metric Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
namespace Elastic.Endpoint
variable {n : ℕ}
local notation "X" => Fin (n+2) → ℝ
variable {ψ : ℝ → ℝ}

variable (n) in
/-- The spike contribution is independent of the thickness. -/
theorem spike_integral (h : ContDiff ℝ 1 ψ)
    (hl : ∀ t, t ≤ -1 → ψ t = 0) (hr : ∀ t, 1 ≤ t → ψ t = 1)
    {s : ℝ} (hs : 1 ≤ s) :
    (∫ x in strip n 1, s/2 * |deriv ψ (s*x 0)|) =
      (∫ t in Ioo (-1:ℝ) 1, |deriv ψ t|) * 2^n := by
  have h0 : 0 < s := lt_of_lt_of_le zero_lt_one hs
  have hu : strip n s⁻¹ ⊆ strip n 1 := by
    intro x hx
    obtain ⟨ha,hb⟩ := strip_mem.mp hx
    exact strip_mem.mpr ⟨lt_of_lt_of_le ha (inv_le_one_of_one_le₀ hs),hb⟩
  let g := fun x : X => s/2 * |deriv ψ (s*x 0)|
  have he : (∫ x in strip n 1, g x) = ∫ x in strip n s⁻¹, g x := by
    have e : EqOn g ((strip n s⁻¹).indicator g) (strip n 1) := by
      intro x hx
      by_cases hy : x ∈ strip n s⁻¹
      · rw [indicator_of_mem hy]
      rw [indicator_of_notMem hy]
      have ht : s⁻¹ ≤ |x 0| := le_of_not_gt
        (fun h' => hy (strip_mem.mpr ⟨h',(strip_mem.mp hx).2⟩))
      have ht' : 1 ≤ |s*x 0| := by
        rw [abs_mul,abs_of_pos h0,mul_comm]
        exact (inv_le_iff_one_le_mul₀ h0).mp ht
      unfold g
      rw [outside_layer h hl hr ht',abs_zero,mul_zero]
    rw [setIntegral_congr_fun (strip_meas n 1) e,integral_indicator (strip_meas n _),
      Measure.restrict_restrict (strip_meas n _), inter_eq_left.mpr hu]
  have ht := strip_integral n s⁻¹ (fun t => s/2 * |deriv ψ (s*t)|) (fun _ => 1)
  simp only [mul_one,setIntegral_const,smul_eq_mul,Real.volume_real_Ioo] at ht
  rw [rescale h0 (fun t => |deriv ψ t|), max_eq_left (by norm_num)] at ht
  exact he.trans (ht.trans (by ring))

variable (n) in
/-- Operator norm estimate for all positive inverse widths s ≥ 1. -/
theorem layer_l1 (h : ContDiff ℝ 1 ψ) (hb : ∀ t, ψ t ∈ Icc (0:ℝ) 1)
    (hl : ∀ t, t ≤ -1 → ψ t = 0) (hr : ∀ t, 1 ≤ t → ψ t = 1)
    {s : ℝ} (hs : 1 ≤ s) :
    (∫ x in strip n 1, ‖fderiv ℝ (layer ψ s) x‖) ≤
      (4 + ∫ t in Ioo (-1:ℝ) 1, |deriv ψ t|) * 2^n := by
  have hg : IntegrableOn (fun x : X => s/2 * |deriv ψ (s*x 0)|) (strip n 1) := by
    apply strip_integrable_one
    have hd := h.continuous_deriv le_rfl
    fun_prop
  have hi : IntegrableOn (fun _ : X => (1:ℝ)) (strip n 1) :=
    integrableOn_const (strip_finite_one n)
  have ht : (∫ x in strip n 1, ‖fderiv ℝ (layer ψ s) x‖) ≤
      ∫ x in strip n 1, 1 + s/2 * |deriv ψ (s*x 0)| := by
    apply integral_mono_ae (layer_integrable h s).norm (hi.add hg)
    filter_upwards [ae_restrict_mem (strip_meas n 1)] with x hx
    exact layer_norm_bound h hb (zero_lt_one.trans_le hs) hx
  rw [integral_add hi hg,setIntegral_const,smul_eq_mul,strip_size n zero_lt_one,
      spike_integral n h hl hr hs] at ht
  exact ht.trans_eq (by ring)

end Elastic.Endpoint
