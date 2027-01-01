import ElasticLayerMass
import ElasticEndStrip

open MeasureTheory Metric Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
namespace Elastic.Endpoint
variable {n : ℕ}
local notation "X" => Fin (n+2) → ℝ
variable {ψ : ℝ → ℝ}

theorem layer_C1 (h : ContDiff ℝ 1 ψ) (s : ℝ) :
    ContDiff ℝ 1 (layer ψ s : (X) → (X)) := by
  unfold layer
  fun_prop

theorem layer_integrable (h : ContDiff ℝ 1 ψ) (s : ℝ) :
    IntegrableOn (fderiv ℝ (layer ψ s)) (strip n 1) :=
  strip_integrable_one ((layer_C1 h s).continuous_fderiv (by norm_num))

theorem layer_norm_bound (h : ContDiff ℝ 1 ψ) (hb : ∀ t, ψ t ∈ Icc (0:ℝ) 1)
    {s : ℝ} (hs : 0 < s) {x : X} (hx : x ∈ strip n 1) :
    ‖fderiv ℝ (layer ψ s) x‖ ≤ 1 + s/2 * |deriv ψ (s*x 0)| := by
  refine (fderiv ℝ (layer ψ s) x).opNorm_le_bound (by positivity) ?_
  intro w
  rw [derivative (h.differentiable (by norm_num)),add_mul,one_mul]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · rw [norm_smul,Real.norm_eq_abs]
    have hm : |1 - ψ (s * x 0) / 2| ≤ 1 := by
      rw [abs_le]
      constructor <;> linarith [(hb (s*x 0)).1,(hb (s*x 0)).2]
    exact mul_le_of_le_one_left (norm_nonneg _) hm
  · rw [norm_smul,Real.norm_eq_abs,abs_div,abs_neg,abs_mul,abs_mul,abs_of_pos hs,
      abs_of_pos (by norm_num : (0:ℝ) < 2)]
    refine (mul_le_of_le_one_right (by positivity) (strip_norm_one hx)).trans ?_
    rw [show s * |deriv ψ (s*x 0)| * |w 0| /2 = s/2 * |deriv ψ (s*x 0)| * |w 0| by ring]
    exact mul_le_mul_of_nonneg_left (by simpa only [Real.norm_eq_abs] using norm_le_pi_norm w 0)
      (by positivity)

/-- The first coordinate determines the limiting well. The derivative is
    already exactly constant once the transition interval misses x. -/
theorem layer_eventual (h : ContDiff ℝ 1 ψ)
    (hl : ∀ t, t ≤ -1 → ψ t = 0) (hr : ∀ t, 1 ≤ t → ψ t = 1)
    {x : X} (hx : x 0 ≠ 0) :
    ∀ᶠ j : ℕ in atTop, fderiv ℝ (layer ψ ((j:ℝ)+1)) x =
      if x 0 < 0 then ContinuousLinearMap.id ℝ (X)
      else (1/2:ℝ) • ContinuousLinearMap.id ℝ (X) := by
  have hpos : 0 < |x 0| := abs_pos.mpr hx
  filter_upwards [(tendsto_natCast_atTop_atTop (R := ℝ)).eventually
    (eventually_ge_atTop (1 / |x 0|))] with j hj
  have hy : 1 ≤ |((j:ℝ)+1) * x 0| := by
    rw [abs_mul,abs_of_pos (show 0 < (j:ℝ)+1 by positivity)]
    exact (div_le_iff₀ hpos).mp (le_trans hj (le_add_of_nonneg_right zero_le_one))
  have hzero := outside_layer h hl hr hy
  apply ContinuousLinearMap.ext
  intro w
  rw [derivative (h.differentiable (by norm_num)),hzero]
  split
  next hneg =>
    rw [abs_of_nonpos (mul_nonpos_of_nonneg_of_nonpos (by positivity) hneg.le)] at hy
    rw [hl _ (by linarith)]
    simp
  next hnon =>
    rw [abs_of_nonneg (mul_nonneg (by positivity) (le_of_not_gt hnon))] at hy
    rw [hr _ hy]
    norm_num

end Elastic.Endpoint
