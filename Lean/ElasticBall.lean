import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open MeasureTheory Metric Module
open scoped ENNReal
noncomputable section
namespace Elastic.Analysis

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]

/- The intersection with a ball around a possible boundary maximum contains a half-radius ball. -/
omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem interior_ball {p : E} (hp : ‖p‖ ≤ 1) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 2) :
    ball ((1 - r/2) • p) (r/2) ⊆ ball p r ∩ ball (0 : E) 1 := by
  intro x hx
  let z := (1 - r/2) • p
  have h : dist x z < r/2 := mem_ball.mp hx
  have hz : dist z p ≤ r / 2 := by
    unfold z
    rw [dist_eq_norm, sub_smul, one_smul, sub_right_comm, sub_self, zero_sub, norm_neg,
      norm_smul, Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact mul_le_of_le_one_right (by positivity) hp
  have hz0 : dist z 0 ≤ 1 - r/2 := by
    unfold z
    rw [dist_zero_right, norm_smul, Real.norm_eq_abs, abs_of_nonneg (by linarith)]
    exact mul_le_of_le_one_right (by linarith) hp
  constructor
  · exact mem_ball.mpr ((dist_triangle x z p).trans_lt (by linarith))
  · exact mem_ball.mpr ((dist_triangle x z 0).trans_lt (by linarith))

/-- The precise lower volume bound for the uniform unit ball, before normalization. -/
theorem intersection_volume [Nontrivial E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {p : E} (hp : ‖p‖ ≤ 1) {r : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 2) :
    (r / 2) ^ finrank ℝ E * μ.real (ball (0 : E) 1) ≤
      μ.real (ball p r ∩ ball (0 : E) 1) := by
  have h : μ (ball p r ∩ ball (0 : E) 1) ≠ ∞ :=
    ne_of_lt ((measure_mono Set.inter_subset_right).trans_lt measure_ball_lt_top)
  have h' := measureReal_mono (interior_ball hp hr hr') h
  rw [measureReal_def, Measure.addHaar_ball μ _ (by positivity), ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (by positivity)] at h'
  exact h'

/-- Conditional chord density bound.  Use the endpoint whose coefficient is
    at least one half and zero-extend the nonnegative integrand. -/
theorem conditional_chord {f : E → ℝ} (hf : Integrable f μ) (hn : ∀ x, 0 ≤ f x)
    {a : ℝ} (ha : 1 / 2 ≤ a) (b : E) (U : Set E) :
    (∫ x in U, f (a • x + b) ∂μ) ≤ 2 ^ finrank ℝ E * (∫ z, f z ∂μ) := by
  have hp : 0 < a := by linarith
  have h : Integrable (fun x => f (a • x + b)) μ := (hf.comp_add_right b).comp_smul hp.ne'
  refine (setIntegral_le_integral h (Filter.Eventually.of_forall fun _ => hn _)).trans ?_
  rw [Measure.integral_comp_smul_of_nonneg μ (fun x => f (x + b)) a (hR := hp.le),
    integral_add_right_eq_self f b, smul_eq_mul, ← inv_pow]
  have hb : a⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hp).mpr (by linarith)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hb _)
    (integral_nonneg hn)


private theorem chord_conditioning {f : E → ℝ} (hf : Integrable f μ)
    (hn : ∀ x, 0 ≤ f x) {a : ℝ} (ha : 1 / 2 ≤ a) (b : E → E)
    {U : Set E} (hu : μ U ≠ ∞) :
    (∫ y in U, ∫ x in U, f (a • x + b y) ∂μ ∂μ) ≤
      μ.real U * (2 ^ finrank ℝ E * ∫ z, f z ∂μ) := by
  rw [← smul_eq_mul, ← setIntegral_const]
  exact integral_mono_of_nonneg
    (Filter.Eventually.of_forall fun _ => integral_nonneg fun _ => hn _)
    (integrableOn_const hu) (Filter.Eventually.of_forall fun y => conditional_chord hf hn ha (b y) U)

/-- Both branches of the chord parameter.  The joint integrability hypothesis
    states explicitly where Fubini is used.  U can be any set of finite measure. -/
theorem chord_density {f : E → ℝ} (hf : Integrable f μ)
    (hn : ∀ x, 0 ≤ f x) (t : ℝ) {U : Set E} (hu : μ U ≠ ∞)
    (joint : Integrable (fun z : E × E => f ((1 - t) • z.1 + t • z.2))
      ((μ.restrict U).prod (μ.restrict U))) :
    (∫ z : E × E, f ((1 - t) • z.1 + t • z.2) ∂(μ.restrict U).prod (μ.restrict U)) ≤
      μ.real U * (2 ^ finrank ℝ E * ∫ z, f z ∂μ) := by
  have : IsFiniteMeasure (μ.restrict U) := ⟨by simpa using hu.lt_top⟩
  rcases le_total (1/2 : ℝ) t with ht | ht
  · rw [integral_prod _ joint]
    simp only [add_comm ((1 - t) • _) (t • _)]
    exact chord_conditioning hf hn ht (fun x => (1 - t) • x) hu
  · rw [integral_prod_symm _ joint]
    exact chord_conditioning hf hn (show 1/2 ≤ 1 - t by linarith) (fun y => t • y) hu

end Elastic.Analysis
