import ElasticBall
import Mathlib.MeasureTheory.Integral.Average
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar
import Mathlib.Tactic.FieldSimp

/-!
Geometry and mean estimates for the W¹,¹ truncation in Lemma 4.
The comparison cost is 4^n between two clips of scale ratio at most two.
The centered average hypothesis costs only 2^n at a single scale.
-/
open MeasureTheory Metric Module Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Elastic.Good

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]

def clip (x : E) (r : ℝ) : Set E := ball x r ∩ ball (0 : E) 1

def centered (μ : Measure E) (d : E → ℝ) (x : E) : Prop :=
  ∀ r : ℝ, 0 < r → r ≤ 2 →
    (⨍ z in ball x r, (ball (0 : E) 1).indicator d z ∂μ) ≤ 1

omit [BorelSpace E] in
theorem clip_finite (μ : Measure E) [Measure.IsAddHaarMeasure μ] (x : E) (r : ℝ) :
    μ (clip x r) ≠ ∞ :=
  ne_of_lt ((measure_mono (show clip x r ⊆ ball x r from inter_subset_left)).trans_lt
    measure_ball_lt_top)

omit [BorelSpace E] in
theorem clip_pos (μ : Measure E) [Measure.IsAddHaarMeasure μ] {x : E}
    (hx : x ∈ ball (0 : E) 1) {r : ℝ} (hr : 0 < r) :
    0 < μ.real (clip x r) :=
  ENNReal.toReal_pos ((isOpen_ball.inter isOpen_ball).measure_ne_zero μ
    ⟨x, mem_ball_self hr, hx⟩) (clip_finite μ x r)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem clip_mono {x : E} {r R : ℝ} (h : r ≤ R) :
    clip x r ⊆ clip x R := fun _ hz => ⟨ball_subset_ball h hz.1, hz.2⟩

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [NormedSpace ℝ E] in
theorem clip_pair {x y : E} (hx : x ∈ ball (0 : E) 1) (hy : y ∈ ball (0 : E) 1) :
    dist x y ≤ 2 ∧ clip x (dist x y) ⊆ clip x (min (2 * dist x y) 2) ∧
      clip y (dist x y) ⊆ clip x (min (2 * dist x y) 2) := by
  have hxy : dist x y ≤ 2 := by
    linarith [dist_triangle x 0 y, mem_ball.mp hx, mem_ball.mp hy, dist_comm (0 : E) y]
  refine ⟨hxy, clip_mono (le_min (by linarith [dist_nonneg (x := x) (y := y)]) hxy), ?_⟩
  intro z hz
  refine ⟨mem_ball.mpr (lt_min ?_ ?_), hz.2⟩
  · linarith [dist_triangle z y x, mem_ball.mp hz.1, dist_comm y x]
  · linarith [dist_triangle z 0 x, mem_ball.mp hz.2, mem_ball.mp hx, dist_comm (0 : E) x]

/-- A full ball on the left and a clipped ball on the right, possibly
with different centers. Choose b=2 for R=r and b=4 for R≤2r. -/
theorem ball_volume_ratio [Nontrivial E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {y : E} (hy : y ∈ ball (0 : E) 1) {r R b : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 2)
    (hR : 0 ≤ R) (hb : 0 ≤ b) (hscale : R ≤ b * (r/2)) (x : E) :
    μ.real (ball x R) ≤ b ^ finrank ℝ E * μ.real (clip y r) := by
  have hy' : ‖y‖ ≤ 1 := by simpa only [dist_zero_right] using (mem_ball.mp hy).le
  have low := Elastic.Analysis.intersection_volume μ hy' hr hr'
  refine le_trans ?_ (mul_le_mul_of_nonneg_left low (pow_nonneg hb _))
  rw [measureReal_def, Measure.addHaar_ball μ x hR, ENNReal.toReal_mul,
    ENNReal.toReal_ofReal (pow_nonneg hR _), ← mul_assoc, ← mul_pow]
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hR hscale _) ENNReal.toReal_nonneg

theorem clip_volume_ratio [Nontrivial E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {y : E} (hy : y ∈ ball (0 : E) 1) {r R : ℝ} (hr : 0 ≤ r) (hr' : r ≤ 2)
    (hR : 0 ≤ R) (hscale : R ≤ 2*r) (x : E) :
    μ.real (clip x R) ≤ 4 ^ finrank ℝ E * μ.real (clip y r) :=
  (measureReal_mono (show clip x R ⊆ ball x R from inter_subset_left)
    measure_ball_lt_top.ne).trans
      (ball_volume_ratio μ hy hr hr' hR (by norm_num) (by linarith) x)

/-- Transfer a centered bound on the zero extension of d to the integral
of a gradient majorant g on the actual intersection, including near the boundary. -/
theorem gradient_integral_bound [Nontrivial E] {g d : E → ℝ} {M : ℝ}
    (ig : IntegrableOn g (ball (0 : E) 1) μ) (id : IntegrableOn d (ball (0 : E) 1) μ)
    (hgd : ∀ᵐ z ∂μ.restrict (ball (0 : E) 1), g z ≤ d z + M)
    {x : E} (hx : x ∈ ball (0 : E) 1) (hgood : centered μ d x)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 2) :
    (∫ z in clip x r, g z ∂μ) ≤ (2 ^ finrank ℝ E + M) * μ.real (clip x r) := by
  have hmax := hgood r hr hr'
  have hvol : 0 < μ.real (ball x r) :=
    ENNReal.toReal_pos (measure_ball_pos _ _ hr).ne' measure_ball_lt_top.ne
  rw [setAverage_eq, smul_eq_mul, ← div_eq_inv_mul, div_le_iff₀ hvol, one_mul,
    setIntegral_indicator measurableSet_ball] at hmax
  have hd : (∫ z in clip x r, d z ∂μ) ≤ 2 ^ finrank ℝ E * μ.real (clip x r) :=
    hmax.trans (ball_volume_ratio μ hx hr.le hr' hr.le zero_le_two (by linarith) x)
  have hsub : clip x r ⊆ ball (0 : E) 1 := inter_subset_right
  have hc : IntegrableOn (fun _ => M) (clip x r) μ := integrableOn_const (clip_finite μ x r)
  have hi := id.mono_set hsub
  calc
    _ ≤ ∫ z in clip x r, d z + M ∂μ :=
      integral_mono_ae (ig.mono_set hsub) (hi.add hc)
        (ae_restrict_of_ae_restrict_of_subset hsub hgd)
    _ ≤ _ := by
      rw [integral_add hi hc, setIntegral_const, smul_eq_mul, add_mul, mul_comm M]
      exact add_le_add_left hd _

section Means
variable {X V : Type*} [MeasurableSpace X] {ν : Measure X}
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]

/-- Compare the mean on A to an arbitrary constant using a larger region D. -/
theorem mean_comparison {A D : Set X} (hsub : A ⊆ D)
    (hfin : ν D ≠ ∞) {f : X → V} (hf : IntegrableOn f D ν) (c : V) :
    ν.real A * dist (⨍ z in A, f z ∂ν) c ≤ ∫ z in D, ‖f z - c‖ ∂ν := by
  have hfa : ν A ≠ ∞ := ne_top_of_le_ne_top hfin (measure_mono hsub)
  have hca : IntegrableOn (fun _ => c) A ν := integrableOn_const hfa
  have hcd : IntegrableOn (fun _ => c) D ν := integrableOn_const hfin
  calc
    _ = ‖∫ z in A, f z - c ∂ν‖ := by
      rw [integral_sub (hf.mono_set hsub) hca, setIntegral_const,
        ← measure_smul_setAverage f hfa, ← smul_sub, norm_smul,
        Real.norm_eq_abs, abs_of_nonneg measureReal_nonneg, dist_eq_norm]
    _ ≤ ∫ z in A, ‖f z - c‖ ∂ν := norm_integral_le_integral_norm _
    _ ≤ _ := setIntegral_mono_set (hf.sub hcd).norm
      (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun _ hx => hsub hx)
end Means
end Elastic.Good
