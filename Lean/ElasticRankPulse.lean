import Mathlib.MeasureTheory.Integral.IntervalIntegral.Periodic
import Mathlib.MeasureTheory.Integral.IntervalIntegral.LebesgueDifferentiationThm
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp

/-! An actual one-periodic primitive for the simple laminate. -/
noncomputable section
namespace Elastic.Rank
open MeasureTheory Set Filter intervalIntegral
open scoped Topology
variable {θ : ℝ}
def pulse (θ t : ℝ) := if Int.fract t < θ then 1-θ else -θ

def tooth (θ t : ℝ) := ∫ s in (0:ℝ)..t, pulse θ s

theorem pulse_periodic (θ : ℝ) : Function.Periodic (pulse θ) 1 := by
  intro x
  simp [pulse, Int.fract_add_one]

theorem pulse_measurable (θ : ℝ) : Measurable (pulse θ) := by
  have measurable_fract : Measurable (Int.fract : ℝ → ℝ) := by
    intro s hs
    rw [Int.preimage_fract]
    exact MeasurableSet.iUnion fun z => measurable_id.sub_const _ (hs.inter measurableSet_Ico)
  unfold pulse
  exact Measurable.ite (measurableSet_lt measurable_fract measurable_const)
    measurable_const measurable_const

theorem pulse_bound (h0 : 0 < θ) (h1 : θ < 1) (t : ℝ) : ‖pulse θ t‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_le]
  unfold pulse
  split <;> constructor <;> linarith

theorem pulse_integrable (h0 : 0 < θ) (h1 : θ < 1) (j a b : ℝ) :
    IntervalIntegrable (fun x => pulse θ (j*x)) volume a b := by
  refine (intervalIntegrable_const (c := (1:ℝ))).mono_fun' ?_ ?_
  · exact ((pulse_measurable θ).comp (measurable_const.mul measurable_id)).aestronglyMeasurable
  · exact Eventually.of_forall (fun x => pulse_bound h0 h1 _)

theorem pulse_int (h0 : 0 < θ) (h1 : θ < 1) (a b : ℝ) :
    IntervalIntegrable (pulse θ) volume a b := by
  simpa using pulse_integrable h0 h1 1 a b

theorem pulse_mean (h0 : 0 < θ) (h1 : θ < 1) : (∫ t in (0:ℝ)..1, pulse θ t) = 0 := by
  have ha : (∫ t in (0:ℝ)..θ, pulse θ t) = ∫ _ in (0:ℝ)..θ, 1-θ := by
    apply integral_congr_Ioo_of_le h0.le
    intro t ht
    simp [pulse,Int.fract_eq_self.mpr ⟨ht.1.le, ht.2.trans h1⟩,ht.2]
  have hb : (∫ t in θ..1, pulse θ t) = ∫ _ in θ..1, -θ := by
    apply integral_congr_Ioo_of_le h1.le
    intro t ht
    simp [pulse,Int.fract_eq_self.mpr ⟨(h0.trans ht.1).le,ht.2⟩,ht.1.not_gt]
  rw [← integral_add_adjacent_intervals (pulse_int h0 h1 0 θ) (pulse_int h0 h1 θ 1), ha, hb,
    intervalIntegral.integral_const, intervalIntegral.integral_const, smul_eq_mul, smul_eq_mul]
  ring

theorem tooth_periodic (h0 : 0 < θ) (h1 : θ < 1) : Function.Periodic (tooth θ) 1 := by
  intro t
  unfold tooth
  rw [(pulse_periodic θ).intervalIntegral_add_eq_add 0 t (pulse_int h0 h1),
      zero_add, pulse_mean h0 h1, add_zero]

theorem tooth_lipschitz (h0 : 0 < θ) (h1 : θ < 1) (x y : ℝ) :
    ‖tooth θ x - tooth θ y‖ ≤ |x-y| := by
  unfold tooth
  rw [integral_interval_sub_left (pulse_int h0 h1 0 x) (pulse_int h0 h1 0 y)]
  simpa using norm_integral_le_of_norm_le_const (a := y) (b := x) (f := pulse θ)
    (C := 1) (fun t _ => pulse_bound h0 h1 t)

theorem tooth_slope (h0 : 0 < θ) (h1 : θ < 1) (a b : ℝ) :
    ∀ᵐ x : ℝ, x ∈ uIcc a b → 0 ∈ uIcc a b → HasDerivAt (tooth θ) (pulse θ x) x := by
  filter_upwards [(pulse_int h0 h1 a b).ae_hasDerivAt_integral] with x hx
  exact fun h hx0 => hx h 0 hx0

theorem tooth_slope_ae (h0 : 0 < θ) (h1 : θ < 1) :
    ∀ᵐ x : ℝ, HasDerivAt (tooth θ) (pulse θ x) x := by
  have hi : LocallyIntegrable (pulse θ) volume := by
    intro x
    exact ⟨Ioc (x-1) (x+1), Ioc_mem_nhds (by linarith) (by linarith),
      (pulse_int h0 h1 (x-1) (x+1)).1⟩
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hi] with x hx
  exact hx 0

theorem pulse_cell (h0 : 0 < θ) (h1 : θ < 1) {j : ℝ} (hj : 0 < j) (a : ℝ) :
    (∫ x in a..a+j⁻¹, pulse θ (j*x)) = 0 := by
  rw [integral_comp_mul_left _ hj.ne', mul_add, mul_inv_cancel₀ hj.ne',
    (pulse_periodic θ).intervalIntegral_add_eq (j*a) 0, zero_add, pulse_mean h0 h1, smul_zero]

end Elastic.Rank
