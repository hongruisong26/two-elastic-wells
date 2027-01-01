import Mathlib.Tactic.LinearCombination
import ElasticChord
import Mathlib.Analysis.Calculus.LocalExtr.Basic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Deriv

open MeasureTheory
open scoped RealInnerProductSpace

noncomputable section
namespace Elastic.Analysis

variable {Ω ι : Type*} [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem ic {f : Ω → ℝ} (hc : Continuous f) : Integrable f μ :=
  hc.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

/-- Contribution of coordinates i,j to ‖Qᵀ f - R(t) x‖², with Qᵀ f = X - v.
    R(t) is the standard oriented rotation in the ij-plane. -/
def pairCost (a b x y t : ℝ) : ℝ :=
  (x - a - (Real.cos t * x - Real.sin t * y)) ^ 2 +
  (y - b - (Real.sin t * x + Real.cos t * y)) ^ 2

private theorem pairCost_change (a b x y t : ℝ) :
    pairCost a b x y t - pairCost a b x y 0 =
    2 * (1 - Real.cos t) * ((x - a) * x + (y - b) * y) +
    2 * Real.sin t * (b * x - a * y) := by
  unfold pairCost
  rw [Real.sin_zero, Real.cos_zero]
  linear_combination (x^2 + y^2) * Real.sin_sq_add_cos_sq t

/-- Criticality is deduced from the integral comparison, without differentiating under the integral. -/
theorem rotation_stationary {a b x y : Ω → ℝ}
    (ha : Continuous a) (hb : Continuous b) (hx : Continuous x) (hy : Continuous y)
    (hmin : ∀ t : ℝ, (∫ p, pairCost (a p) (b p) (x p) (y p) 0 ∂μ) ≤
      ∫ p, pairCost (a p) (b p) (x p) (y p) t ∂μ) :
    (∫ p, a p * y p ∂μ) = ∫ p, b p * x p ∂μ := by
  let A := ∫ p, (x p - a p) * x p + (y p - b p) * y p ∂μ
  let B := ∫ p, b p * x p - a p * y p ∂μ
  have hcost (t : ℝ) : Integrable (fun p => pairCost (a p) (b p) (x p) (y p) t) μ := by
    apply ic
    unfold pairCost
    fun_prop
  have hA : Integrable (fun p => (x p - a p) * x p + (y p - b p) * y p) μ :=
    ic (((hx.sub ha).mul hx).add ((hy.sub hb).mul hy))
  have hB : Integrable (fun p => b p * x p - a p * y p) μ :=
    ic ((hb.mul hx).sub (ha.mul hy))
  have h : IsLocalMin (fun t : ℝ => 2 * (1 - Real.cos t) * A + 2 * Real.sin t * B) 0 := by
    apply Filter.Eventually.of_forall
    intro t
    have ht := sub_nonneg.mpr (hmin t)
    rw [← integral_sub (hcost t) (hcost 0)] at ht
    simp only [pairCost_change] at ht
    rw [integral_add (hA.const_mul _) (hB.const_mul _), integral_const_mul, integral_const_mul] at ht
    simpa only [Real.cos_zero, Real.sin_zero, sub_self, mul_zero, zero_mul, add_zero] using ht
  have hd := ((((Real.hasDerivAt_cos 0).const_sub 1).const_mul 2).mul_const A).add
    (((Real.hasDerivAt_sin 0).const_mul 2).mul_const B)
  have hzero := h.hasDerivAt_eq_zero hd
  unfold B at hzero
  rw [integral_sub] at hzero
  · rw [Real.sin_zero, Real.cos_zero] at hzero
    linarith
  · exact ic (hb.mul hx)
  · exact ic (ha.mul hy)

/-- Lower integrated energy from a neighbourhood of a maximum.  The lower
    volume bound is only needed at that point and up to radius one. -/
theorem energy_near_max {v : ι → Ω → ℝ} (hv : ∀ i, Continuous (v i))
    {p : Ω} {L M d : ℝ} {n : ℕ} (hL : 0 < L) (hm : 0 ≤ M) (hs : M ≤ 2 * L)
    (hp : energy v p = M ^ 2)
    (lip : ∀ y, Real.sqrt (energy v p) - Real.sqrt (energy v y) ≤ L * dist y p)
    (vol : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → d * r ^ n ≤ μ.real (Metric.ball p r)) :
    d / (4 * (2 * L) ^ n) * M ^ (n+2) ≤ ∫ y, energy v y ∂μ := by
  let r := M / (2 * L)
  have hr : 0 ≤ r := by unfold r; positivity
  have h1 : r ≤ 1 := (div_le_one (by positivity)).mpr hs
  have hi : Integrable (energy v) μ := ic (continuous_finsetSum _ fun i _ => (hv i).pow 2)
  have h0 (y : Ω) : 0 ≤ energy v y := Finset.sum_nonneg fun i _ => sq_nonneg _
  have he (y) (hy : y ∈ Metric.ball p r) : (M / 2) ^ 2 ≤ energy v y := by
    have hdy := Metric.mem_ball.mp hy
    have h' : L * dist y p < M / 2 := by
      unfold r at hdy
      rw [lt_div_iff₀ (by positivity)] at hdy
      linarith
    have hx := lip y
    rw [hp, Real.sqrt_sq hm] at hx
    have hm' : M / 2 ≤ Real.sqrt (energy v y) := by linarith
    exact (pow_le_pow_left₀ (by positivity) hm' 2).trans_eq (Real.sq_sqrt (h0 y))
  calc
    _ = (M/2) ^ 2 * (d * r ^ n) := by unfold r; rw [div_pow M (2 * L) n, pow_add]; field_simp; ring
    _ ≤ (M/2) ^ 2 * μ.real (Metric.ball p r) :=
      mul_le_mul_of_nonneg_left (vol r hr h1) (sq_nonneg _)
    _ ≤ ∫ y in Metric.ball p r, energy v y ∂μ :=
      setIntegral_ge_of_const_le_real measurableSet_ball (measure_ne_top _ _) he hi.integrableOn
    _ ≤ _ := setIntegral_le_integral hi (Filter.Eventually.of_forall h0)

/-- Direct path from the rotation comparison and chord L¹ estimate to the
    superlinear displacement bound.  Here a is the covariance scalar, d the
    lower volume constant, L the Lipschitz bound, and C the chord constant. -/
theorem displacement_growth [DecidableEq ι] {v X : ι → Ω → ℝ}
    (hv : ∀ i, Continuous (v i)) (hx : ∀ i, Continuous (X i))
    (mv : ∀ i, (∫ x, v i x ∂μ) = 0) (mx : ∀ i, (∫ x, X i x ∂μ) = 0)
    {a : ℝ} (ha : 0 < a) (iso : ∀ i j, (∫ x, X i x * X j x ∂μ) = if i = j then a else 0)
    (hmin : ∀ i j, i ≠ j → ∀ t : ℝ,
      (∫ p, pairCost (v i p) (v j p) (X i p) (X j p) 0 ∂μ) ≤
        ∫ p, pairCost (v i p) (v j p) (X i p) (X j p) t ∂μ)
    {p : Ω} {L M d C err : ℝ} {n : ℕ} (hL : 0 < L) (hm : 0 ≤ M) (hs : M ≤ 2 * L)
    (hd : 0 < d) (hc : 0 ≤ C) (herr : 0 ≤ err)
    (bv : ∀ x, energy v x ≤ M ^ 2) (bx : ∀ x, energy X x ≤ 1)
    (hp : energy v p = M ^ 2)
    (lip : ∀ y, Real.sqrt (energy v p) - Real.sqrt (energy v y) ≤ L * dist y p)
    (vol : ∀ r : ℝ, 0 ≤ r → r ≤ 1 → d * r ^ n ≤ μ.real (Metric.ball p r))
    (ch : (∫ z, |chord v X z| ∂μ.prod μ) ≤ C * err) :
    (∫ x, energy v x ∂μ) ≤
      (2 * C / a) * ((2 * C / a) / (d / (4 * (2 * L) ^ n))) ^ (1 / ((n : ℝ) + 1)) *
        err ^ (1 + 1 / ((n : ℝ) + 1) : ℝ) := by
  have symm (i j) : (∫ p, v i p * X j p ∂μ) = ∫ p, v j p * X i p ∂μ := by
    by_cases h : i = j
    · rw [h]
    exact rotation_stationary (hv i) (hv j) (hx i) (hx j) (hmin i j h)
  have h := (chord_L1 hv hx mv mx iso symm hm bv bx).trans
    (mul_le_mul_of_nonneg_left ch (by positivity))
  apply exponent_gain n hm (by positivity) (by positivity) herr
    (energy_near_max hv hL hm hs hp lip vol)
  apply (mul_le_mul_iff_right₀ (show 0 < 2 * a by positivity)).mp
  exact h.trans_eq (by field_simp; ring)
end Elastic.Analysis
