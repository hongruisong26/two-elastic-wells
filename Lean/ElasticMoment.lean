import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open MeasureTheory
open scoped RealInnerProductSpace

noncomputable section
namespace Elastic.Analysis

/-- The radial coefficient in (2). -/
def gapConst (n : ℕ) : ℝ := 4 / (((n : ℝ) + 2) * (n + 4))

theorem gapConst_pos (n : ℕ) : 0 < gapConst n := by unfold gapConst; positivity

/-- Weight and volume measure in the radial integral for degree j+1. -/
def radial (n j t : ℕ) := ∫ r : ℝ in (0 : ℝ)..1, r ^ (n + 2*j + 1 + t)

theorem radial_gap (n j : ℕ) :
    (gapConst n + (n : ℝ) / (n + 2)) * radial n j 0 ≤ radial n j 2 := by
  have e : gapConst n + (n : ℝ) / (n + 2) = ((n : ℝ) + 2) / (n + 4) := by
    unfold gapConst
    field_simp
    ring
  rw [e]
  unfold radial
  simp only [integral_pow, one_pow, zero_pow (Nat.succ_ne_zero _), sub_zero, Nat.cast_add,
    Nat.cast_one, Nat.cast_zero, Nat.cast_mul, Nat.cast_ofNat]
  field_simp
  linarith [Nat.cast_nonneg (α := ℝ) j]

/-- Sum the nonnegative modes without subtracting infinite sums term by term. -/
theorem series_gap {n : ℕ} {b : ℕ → ℝ} {U W : ℝ} (hb : ∀ j, 0 ≤ b j)
    (hu : HasSum (fun j => b j * radial n j 0) U)
    (hw : HasSum (fun j => b j * radial n j 2) W) :
    gapConst n * U ≤ W - (n : ℝ) / (n + 2) * U := by
  have s : (gapConst n + (n : ℝ) / (n + 2)) * U ≤ W := by
    apply hasSum_le _ (hu.mul_left _) hw
    intro j
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left (radial_gap n j) (hb j)
  linarith

section Moment
variable {E Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

omit [InnerProductSpace ℝ E] in
private theorem isq {g : Ω → E} (hg : MemLp g 2 μ) :
    Integrable (fun x => ‖g x‖ ^ 2) μ :=
  MemLp.integrable_norm_pow' (p := 2) (by simpa using hg)

/-- Orthogonal projection identity including all integrability obligations. -/
theorem orthogonal_split {G R : Ω → E} (hg : MemLp G 2 μ) (hr : MemLp R 2 μ)
    (orth : (∫ x, ⟪G x, R x⟫ ∂μ) = 0) :
    (∫ x, ‖G x + R x‖ ^ 2 ∂μ) = (∫ x, ‖G x‖ ^ 2 ∂μ) + ∫ x, ‖R x‖ ^ 2 ∂μ := by
  have hi : Integrable (fun x => ⟪G x, R x⟫) μ := by
    refine ((isq hg).add (isq hr)).mono'
      (hg.aestronglyMeasurable.inner (𝕜 := ℝ) hr.aestronglyMeasurable) ?_
    filter_upwards with x
    change ‖⟪G x, R x⟫‖ ≤ ‖G x‖ ^ 2 + ‖R x‖ ^ 2
    rw [Real.norm_eq_abs]
    refine (abs_real_inner_le_norm _ _).trans ?_
    nlinarith [sq_nonneg (‖G x‖ - ‖R x‖)]
  simp only [norm_add_sq_real]
  rw [integral_add, integral_add, integral_const_mul, orth]
  · ring
  · exact isq hg
  · exact hi.const_mul 2
  · exact (isq hg).add (hi.const_mul 2)
  · exact isq hr

/-- Young loss from the mixed term, and the full loss from the signed pure remainder. -/
theorem weighted_error (g r : E) {q l : ℝ} (hq : |q| ≤ 1) (hl : 0 < l) :
    q * ‖g‖ ^ 2 ≤ q * ‖g + r‖ ^ 2 + l / 2 * ‖g‖ ^ 2 + (1 + 2 / l) * ‖r‖ ^ 2 := by
  have h : -(q * ⟪g, r⟫) ≤ ‖g‖ * ‖r‖ := by
    refine (neg_le_abs _).trans ?_
    rw [abs_mul]
    exact (mul_le_of_le_one_left (abs_nonneg _) hq).trans (abs_real_inner_le_norm g r)
  have hy : 2 * ‖g‖ * ‖r‖ ≤ l / 2 * ‖g‖ ^ 2 + 2 / l * ‖r‖ ^ 2 := by
    field_simp
    nlinarith [sq_nonneg (l * ‖g‖ - 2 * ‖r‖)]
  rw [norm_add_sq_real]
  linarith [mul_le_mul_of_nonneg_right (abs_le.mp hq).1 (sq_nonneg ‖r‖)]

omit [InnerProductSpace ℝ E] in
private theorem isigned {q : Ω → ℝ} {G : Ω → E} (hg : MemLp G 2 μ)
    (hq : Integrable q μ) (hb : ∀ᵐ x ∂μ, ‖q x‖ ≤ 1) :
    Integrable (fun x => q x * ‖G x‖ ^ 2) μ :=
  (isq hg).bdd_mul hq.aestronglyMeasurable hb

/-- Translating the signed quadratic moment costs only the first moment of the defect. -/
theorem center_moment [CompleteSpace E] {q : Ω → ℝ} {F K : Ω → E}
    (hf : MemLp F 2 μ) (A : E) (hq : Integrable q μ)
    (hb : ∀ᵐ x ∂μ, ‖q x‖ ≤ 1) (hz : (∫ x, q x ∂μ) = 0)
    (cubic : ‖∫ x, q x • F x ∂μ‖ ≤ ∫ x, ‖K x‖ ∂μ) :
    (∫ x, q x * ‖F x - A‖ ^ 2 ∂μ) ≤
      (∫ x, q x * ‖F x‖ ^ 2 ∂μ) + 2 * ‖A‖ * ∫ x, ‖K x‖ ∂μ := by
  have e (x : Ω) : q x * ‖F x - A‖ ^ 2 = q x * ‖F x‖ ^ 2
      - 2 * ⟪A, q x • F x⟫ + q x * ‖A‖ ^ 2 := by
    rw [norm_sub_sq_real, real_inner_smul_right, real_inner_comm A]
    ring
  have hi : Integrable (fun x => q x • F x) μ :=
    (hf.integrable (by norm_num)).bdd_smul 1 hq.aestronglyMeasurable hb
  have hm : Integrable (fun x => 2 * ⟪A, q x • F x⟫) μ :=
    (hi.const_inner (𝕜 := ℝ) A).const_mul 2
  simp only [e]
  rw [integral_add, integral_sub, integral_const_mul, integral_mul_const, hz,
    integral_inner (𝕜 := ℝ) hi]
  · have h := (neg_le_abs _).trans ((abs_real_inner_le_norm A _).trans
      (mul_le_mul_of_nonneg_left cubic (norm_nonneg A)))
    linarith
  · exact isigned hf hq hb
  · exact hm
  · exact (isigned hf hq hb).sub hm
  · exact hq.mul_const _

/-- Stability of a positive moment gap under an orthogonal L² perturbation.
    The weight need not be nonnegative. -/
theorem gap_perturb {q : Ω → ℝ} {G R : Ω → E} {l : ℝ} (hl : 0 < l)
    (hg : MemLp G 2 μ) (hr : MemLp R 2 μ)
    (hq : Integrable q μ) (hb : ∀ᵐ x ∂μ, ‖q x‖ ≤ 1)
    (orth : (∫ x, ⟪G x, R x⟫ ∂μ) = 0)
    (gap : l * (∫ x, ‖G x‖ ^ 2 ∂μ) ≤ ∫ x, q x * ‖G x‖ ^ 2 ∂μ) :
    l / 2 * (∫ x, ‖G x + R x‖ ^ 2 ∂μ) ≤
      (∫ x, q x * ‖G x + R x‖ ^ 2 ∂μ) + (1 + 2 / l + l / 2) * (∫ x, ‖R x‖ ^ 2 ∂μ) := by
  have hgR : Integrable (fun x => q x * ‖G x + R x‖ ^ 2) μ := isigned (hg.add hr) hq hb
  have hg' := (isq hg).const_mul (l / 2)
  have hr' := (isq hr).const_mul (1 + 2 / l)
  have h : (∫ x, q x * ‖G x‖ ^ 2 ∂μ) ≤
      ∫ x, q x * ‖G x + R x‖ ^ 2 + l / 2 * ‖G x‖ ^ 2 + (1 + 2 / l) * ‖R x‖ ^ 2 ∂μ := by
    apply integral_mono_ae (isigned hg hq hb)
    · exact (hgR.add hg').add hr'
    · filter_upwards [hb] with x hbx
      exact weighted_error (G x) (R x) (by simpa using hbx) hl
  rw [integral_add, integral_add, integral_const_mul, integral_const_mul] at h
  · rw [orthogonal_split hg hr orth]
    linarith
  · exact hgR
  · exact hg'
  · exact hgR.add hg'
  · exact hr'

/-- Lemma 2 after harmonic replacement and the weak tests.  In the manuscript,
    K = F - P, G = Dh - A and R = F - Dh.  No boundary trace of P occurs. -/
theorem moment_bound [CompleteSpace E] {q : Ω → ℝ} {F K G R : Ω → E} {A : E} {l : ℝ}
    (hl : 0 < l) (hf : MemLp F 2 μ) (hk : MemLp K 2 μ)
    (hg : MemLp G 2 μ) (hr : MemLp R 2 μ)
    (hq : Integrable q μ) (hb : ∀ᵐ x ∂μ, ‖q x‖ ≤ 1) (hz : (∫ x, q x ∂μ) = 0)
    (split : ∀ᵐ x ∂μ, F x - A = G x + R x)
    (orth : (∫ x, ⟪G x, R x⟫ ∂μ) = 0)
    (test : (∫ x, ⟪K x - R x, R x⟫ ∂μ) = 0)
    (cubic : ‖∫ x, q x • F x ∂μ‖ ≤ ∫ x, ‖K x‖ ∂μ)
    (gap : l * (∫ x, ‖G x‖ ^ 2 ∂μ) ≤ ∫ x, q x * ‖G x‖ ^ 2 ∂μ) :
    l / 2 * (∫ x, ‖F x - A‖ ^ 2 ∂μ) ≤
      (∫ x, q x * ‖F x‖ ^ 2 ∂μ) + 2 * ‖A‖ * (∫ x, ‖K x‖ ∂μ) +
      (1 + 2 / l + l / 2) * (∫ x, ‖K x‖ ^ 2 ∂μ) := by
  have proj := orthogonal_split (hk.sub hr) hr test
  simp only [Pi.sub_apply, sub_add_cancel] at proj
  have hkr : (∫ x, ‖R x‖ ^ 2 ∂μ) ≤ ∫ x, ‖K x‖ ^ 2 ∂μ := by
    rw [proj]
    exact le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)
  have u : (∫ x, ‖F x - A‖ ^ 2 ∂μ) = ∫ x, ‖G x + R x‖ ^ 2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [split] with x hx
    rw [hx]
  have w : (∫ x, q x * ‖G x + R x‖ ^ 2 ∂μ) = ∫ x, q x * ‖F x - A‖ ^ 2 ∂μ := by
    apply integral_congr_ae
    filter_upwards [split] with x hx
    rw [hx]
  rw [u]
  exact (gap_perturb hl hg hr hq hb orth gap).trans
    (add_le_add (w.trans_le (center_moment hf A hq hb hz cubic))
      (mul_le_mul_of_nonneg_left hkr (by positivity)))

end Moment
end Elastic.Analysis
