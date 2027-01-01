import ElasticMoment
import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.Analysis.InnerProductSpace.PiL2

open MeasureTheory
open scoped RealInnerProductSpace
noncomputable section
namespace Elastic.Analysis

variable {E Ω ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [Fintype ι]

/-- The cubic test field, with dimension n. -/
def zeta (n : ℕ) (x : E) := ((n : ℝ) + 2)⁻¹ • ((‖x‖ ^ 2 - 1) • x)

/-- Its action on each row. -/
def dzeta (n : ℕ) (x y : E) :=
  ((n : ℝ) + 2)⁻¹ • ((‖x‖ ^ 2 - 1) • y + (2 * ⟪x,y⟫) • x)

theorem zeta_derivative (n : ℕ) (x y : E) :
    HasDerivAt (fun t : ℝ => zeta n (x + t • y)) (dzeta n x y) 0 := by
  have h : HasDerivAt (fun t : ℝ => x + t • y) y 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const y).const_add x
  simpa only [zeta, dzeta, zero_smul, add_zero, add_comm] using!
    (((h.norm_sq.sub_const 1).smul h).const_smul (((n : ℝ) + 2)⁻¹))

theorem dzeta_selfadjoint (n : ℕ) (x y z : E) :
    ⟪dzeta n x y, z⟫ = ⟪y, dzeta n x z⟫ := by
  simp only [dzeta, real_inner_smul_left, real_inner_smul_right, inner_add_left, inner_add_right]
  rw [real_inner_comm x y]
  ring

theorem boundary_flux (n : ℕ) {x : E} (hx : ‖x‖ = 1) :
    zeta n x = 0 ∧ dzeta n x x = (‖x‖ ^ 2 - (n : ℝ) / (n + 2)) • x := by
  simp only [zeta, dzeta, real_inner_self_eq_norm_sq, hx, one_pow, sub_self, zero_smul,
    smul_zero, zero_add, mul_one, smul_smul, true_and]
  congr 1
  field_simp
  ring

theorem dzeta_contraction (n : ℕ) {x : E} (hx : ‖x‖ ≤ 1) (y : E) :
    ‖dzeta n x y‖ ≤ ‖y‖ := by
  have h1 : ‖x‖ ^ 2 ≤ 1 := by nlinarith [norm_nonneg x]
  unfold dzeta
  rw [norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_le_iff₀ (by positivity)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_eq_abs, Real.norm_eq_abs, abs_of_nonpos (sub_nonpos.mpr h1),
    abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  calc
    _ ≤ -(‖x‖ ^ 2 - 1) * ‖y‖ + 2 * (‖x‖ * ‖y‖) * ‖x‖ := by
      exact add_le_add le_rfl (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left (abs_real_inner_le_norm x y) (by norm_num)) (norm_nonneg _))
    _ ≤ _ := by nlinarith [mul_le_mul_of_nonneg_right h1 (norm_nonneg y),
      mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (norm_nonneg y)]

abbrev Rows (ι E : Type*) [NormedAddCommGroup E] := PiLp 2 (fun _ : ι => E)

def rowAction (n : ℕ) (x : E) (K : Rows ι E) : Rows ι E :=
  WithLp.toLp 2 fun i => dzeta n x (K i)

theorem row_contraction (n : ℕ) {x : E} (hx : ‖x‖ ≤ 1) (K : Rows ι E) :
    ‖rowAction n x K‖ ≤ ‖K‖ := by
  rw [← sq_le_sq₀ (norm_nonneg _) (norm_nonneg _), PiLp.norm_sq_eq_of_L2, PiLp.norm_sq_eq_of_L2]
  exact Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) (dzeta_contraction n hx (K i)) 2


variable [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

/-- Lemma 2 in row form. Inputs from the PDE are stated as weak identities,
    and the two scalar series are the orthogonal spherical expansion of |G|².
    The radial powers, summation, signed error terms and final constants are derived. -/
theorem ball_moment [CompleteSpace E] {n : ℕ} {X : Ω → E}
    {F K G R : Ω → Rows ι E} {A : Rows ι E}
    (hf : MemLp F 2 μ) (hk : MemLp K 2 μ) (hg : MemLp G 2 μ) (hr : MemLp R 2 μ)
    (hx : MemLp X 2 μ) (hb : ∀ᵐ x ∂μ, ‖X x‖ ≤ 1)
    (mean : (∫ x, ‖X x‖ ^ 2 ∂μ) = (n : ℝ) / (n + 2))
    (split : ∀ᵐ x ∂μ, F x - A = G x + R x)
    (orth : (∫ x, ⟪G x, R x⟫ ∂μ) = 0)
    (test : (∫ x, ⟪K x - R x, R x⟫ ∂μ) = 0)
    (weak : (∫ x, (‖X x‖ ^ 2 - (n : ℝ) / (n + 2)) • F x ∂μ) =
      ∫ x, rowAction n (X x) (K x) ∂μ)
    {b : ℕ → ℝ} (bn : ∀ j, 0 ≤ b j)
    (unweighted : HasSum (fun j => b j * radial n j 0) (∫ x, ‖G x‖ ^ 2 ∂μ))
    (weighted : HasSum (fun j => b j * radial n j 2) (∫ x, ‖X x‖ ^ 2 * ‖G x‖ ^ 2 ∂μ)) :
    gapConst n / 2 * (∫ x, ‖F x - A‖ ^ 2 ∂μ) ≤
      (∫ x, (‖X x‖ ^ 2 - (n : ℝ) / (n + 2)) * ‖F x‖ ^ 2 ∂μ)
      + 2 * ‖A‖ * (∫ x, ‖K x‖ ∂μ)
      + (1 + 2 / gapConst n + gapConst n / 2) * (∫ x, ‖K x‖ ^ 2 ∂μ) := by
  let q := fun x => ‖X x‖ ^ 2 - (n : ℝ) / (n + 2)
  have hi : Integrable (fun x => ‖X x‖ ^ 2) μ :=
    MemLp.integrable_norm_pow' (p := 2) (by simpa using hx)
  have hG : Integrable (fun x => ‖G x‖ ^ 2) μ :=
    MemLp.integrable_norm_pow' (p := 2) (by simpa using hg)
  have hq : Integrable q μ := hi.sub (integrable_const _)
  have hq0 : (∫ x, q x ∂μ) = 0 := by
    unfold q
    rw [integral_sub hi (integrable_const _), mean]
    simp
  have hr2 : ∀ᵐ x ∂μ, ‖‖X x‖ ^ 2‖ ≤ 1 := by
    filter_upwards [hb] with x h
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)]
    nlinarith [norm_nonneg (X x)]
  have hq1 : ∀ᵐ x ∂μ, ‖q x‖ ≤ 1 := by
    filter_upwards [hr2] with x h
    rw [Real.norm_eq_abs, abs_of_nonneg (sq_nonneg _)] at h
    have hc : (n : ℝ) / (n + 2) ≤ 1 := (div_le_one (by positivity)).mpr (by linarith)
    have hd : 0 ≤ (n : ℝ) / (n + 2) := by positivity
    unfold q
    rw [Real.norm_eq_abs, abs_le]
    constructor <;> linarith [sq_nonneg ‖X x‖]
  apply moment_bound (gapConst_pos n) hf hk hg hr hq hq1 hq0 split orth test
  · unfold q
    rw [weak]
    refine (norm_integral_le_integral_norm _).trans ?_
    apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
      (hk.integrable (by norm_num)).norm
    filter_upwards [hb] with x h
    exact row_contraction n h (K x)
  · unfold q
    simp only [sub_mul]
    rw [integral_sub (hG.bdd_mul hi.aestronglyMeasurable hr2) (hG.const_mul _),
      integral_const_mul]
    exact series_gap bn unweighted weighted

end Elastic.Analysis
