import Mathlib.Analysis.Calculus.ContDiff.RCLike
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.Calculus.FDeriv.Measurable
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! A compactly supported Lipschitz vector field has integral of each directional
derivative zero, assuming almost everywhere Fréchet differentiability.
We use the right-hand difference quotients of the entire vector field. -/
noncomputable section
namespace Elastic.Sobolev
open MeasureTheory Measure Filter Set Metric
open scoped NNReal ENNReal Topology ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def shiftQuotient (g : E → E) (v : E) (t : ℝ) (x : E) : E :=
  t⁻¹ • (g (x + t • v) - g x)

theorem shift_limit {g : E → E} {x : E} (hx : DifferentiableAt ℝ g x) (v : E) :
    Tendsto (fun t : ℝ => shiftQuotient g v t x) (𝓝[>] 0) (𝓝 (fderiv ℝ g x v)) := by
  have hline : HasDerivAt (fun t : ℝ => x + t • v) v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add x)
  have hd := hx.hasFDerivAt.comp_hasDerivAt_of_eq 0 hline (by simp)
  simpa only [Function.comp_apply,zero_smul,add_zero,zero_add,shiftQuotient] using
    hd.tendsto_slope_zero_right

theorem shift_bound {g : E → E} {C : ℝ} (hl : ∀ x y : E, ‖g x - g y‖ ≤ C * ‖x-y‖)
    (v : E) {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) (x : E) :
    ‖shiftQuotient g v t x‖ ≤
      (cthickening ‖v‖ (tsupport g)).indicator (fun _ => C * ‖v‖) x := by
  have hp : 0 < t := ht.1
  by_cases hx : x ∈ cthickening ‖v‖ (tsupport g)
  · rw [indicator_of_mem hx,shiftQuotient,norm_smul,Real.norm_eq_abs,
      abs_of_pos (inv_pos.mpr hp)]
    rw [inv_mul_le_iff₀ hp]
    calc
      _ ≤ C * ‖(x + t • v) - x‖ := hl _ _
      _ = _ := by
        rw [add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_pos hp]
        ring
  · have hx0 : g x = 0 := by
      by_contra hne
      exact hx (self_subset_cthickening _ (subset_tsupport g hne))
    have hx1 : g (x + t • v) = 0 := by
      by_contra hne
      apply hx
      apply mem_cthickening_of_dist_le _ _ _ _ (subset_tsupport g hne)
      rw [dist_eq_norm,sub_add_cancel_left,norm_neg,norm_smul,Real.norm_eq_abs,abs_of_pos hp]
      exact mul_le_of_le_one_left (norm_nonneg v) ht.2
    rw [indicator_of_notMem hx,shiftQuotient,hx0,hx1,sub_self,smul_zero,norm_zero]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem shift_integral_zero {g : E → E} (hi : Integrable g) (v : E) (t : ℝ) :
    (∫ x : E, shiftQuotient g v t x) = 0 := by
  have hi' : Integrable (fun x : E => g (x + t • v)) :=
    (measurePreserving_add_right volume (t • v)).integrable_comp_of_integrable hi
  unfold shiftQuotient
  rw [integral_smul,integral_sub hi' hi,integral_add_right_eq_self,sub_self,smul_zero]

theorem compact_derivative_integral {g : E → E} (hc : Continuous g)
    (hs : HasCompactSupport g) {C : ℝ} (hl : ∀ x y : E, ‖g x - g y‖ ≤ C * ‖x-y‖)
    (hae : ∀ᵐ x : E, DifferentiableAt ℝ g x) (v : E) :
    (∫ x : E, fderiv ℝ g x v) = 0 := by
  let K := cthickening ‖v‖ (tsupport g)
  have hk : IsCompact K := IsCompact.cthickening hs
  have hi : Integrable (K.indicator (fun _ => C * ‖v‖)) := by
    rw [integrable_indicator_iff hk.measurableSet]
    exact continuousOn_const.integrableOn_compact hk
  have hlim : Tendsto (fun t : ℝ => ∫ x, shiftQuotient g v t x) (𝓝[>] 0)
      (𝓝 (∫ x : E, fderiv ℝ g x v)) := by
    apply tendsto_integral_filter_of_dominated_convergence _ _ _ hi
    · filter_upwards [hae] with x hx
      exact shift_limit hx v
    · apply Eventually.of_forall
      intro t
      have ht : Continuous (shiftQuotient g v t) := by
        unfold shiftQuotient
        fun_prop
      exact ht.aestronglyMeasurable
    · filter_upwards [Ioc_mem_nhdsGT zero_lt_one] with t ht
      exact Eventually.of_forall (shift_bound hl v ht)
  have hz := shift_integral_zero (hc.integrable_of_hasCompactSupport hs) v
  simp only [hz] at hlim
  exact tendsto_nhds_unique hlim tendsto_const_nhds

end Elastic.Sobolev
