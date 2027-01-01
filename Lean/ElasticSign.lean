import ElasticFrame
import ElasticPlane

open scoped RealInnerProductSpace
noncomputable section
namespace Elastic.Sign

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  {K : Set (E →L[ℝ] E)} {e f : E} {Q F A : E →L[ℝ] E} {τ χ d L M : ℝ}

/-- For a nonempty family, nonnegativity of the image norm forces τ ≤ 1. -/
theorem gap_le_one (hg : Elastic.Frame.Good K τ (e,f)) (hne : K.Nonempty) : τ ≤ 1 := by
  obtain ⟨A,hA⟩ := hne
  have h := hg.2.2.2 A hA 1 0
  have he : ‖e‖ = 1 := hg.1
  simp only [one_smul, zero_smul, add_zero, he, mul_one] at h
  linarith [norm_nonneg (A e)]

/-- Coefficients of Vᵀ (I - Qᵀ F) V as a real quadratic form.
    There is no symmetry assumption on the operator F. -/
def form (Q F : E →L[ℝ] E) (e f : E) (x y : ℝ) : ℝ :=
  x * ((1 - ⟪Q e,F e⟫) * x + (-⟪Q e,F f⟫) * y) +
  y * ((-⟪Q f,F e⟫) * x + (1 - ⟪Q f,F f⟫) * y)

theorem form_eq (Q F : E →L[ℝ] E) (e f : E) (x y : ℝ) :
    form Q F e f x y =
      (x^2 + y^2) - ⟪Q (x • e + y • f), F (x • e + y • f)⟫ := by
  simp only [form, map_add, map_smul, inner_add_left, inner_add_right,
    real_inner_smul_left, real_inner_smul_right]
  ring

theorem phase_contraction (hg : Elastic.Frame.Good K τ (e,f))
    (phase : (A ∈ Elastic.Rank.SO E ∧ χ = 0) ∨ (A ∈ K ∧ χ = 1)) (x y : ℝ) :
    ‖A (x • e + y • f)‖ ≤ (1 - τ * χ) * ‖x • e + y • f‖ := by
  rcases phase with ⟨hA,rfl⟩ | ⟨hA,rfl⟩
  · rw [hA.2, mul_zero, sub_zero, one_mul]
  · rw [mul_one]
    exact hg.2.2.2 A hA x y

/-- The sharp direction estimate before the loss from τ to τ². -/
theorem quadratic_bound (hg : Elastic.Frame.Good K τ (e,f))
    (hq : Q ∈ Elastic.Rank.SO E)
    (phase : (A ∈ Elastic.Rank.SO E ∧ χ = 0) ∨ (A ∈ K ∧ χ = 1))
    (hd : ‖F-A‖ ≤ d) (x y : ℝ) :
    (τ * χ - d) * (x ^ 2 + y ^ 2) ≤ form Q F e f x y := by
  let z := x • e + y • f
  have hz : ‖z‖ ^ 2 = x ^ 2 + y ^ 2 :=
    Elastic.Frame.pair_norm_sq hg.1 hg.2.1 hg.2.2.1 x y
  have hF : ‖F z‖ ≤ (1 - τ * χ + d) * ‖z‖ := by
    have err : ‖F z - A z‖ ≤ d * ‖z‖ := (F-A).le_of_opNorm_le hd z
    have h := norm_add_le (F z - A z) (A z)
    rw [sub_add_cancel] at h
    have h₀ : ‖A z‖ ≤ (1 - τ * χ) * ‖z‖ := phase_contraction hg phase x y
    linarith
  have h₁ := (le_abs_self _).trans (abs_real_inner_le_norm (Q z) (F z))
  rw [hq.2] at h₁
  have h₂ := h₁.trans (mul_le_mul_of_nonneg_left hF (norm_nonneg _))
  rw [form_eq, ← hz]
  change (τ * χ - d) * ‖z‖ ^ 2 ≤ ‖z‖ ^ 2 - ⟪Q z, F z⟫
  linarith

theorem entry_bound (hq : Q ∈ Elastic.Rank.SO E) (hf : ‖F‖ ≤ L)
    {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    |⟪Q x,F y⟫| ≤ L := by
  have h := abs_real_inner_le_norm (Q x) (F y)
  rw [hq.2, hx, one_mul] at h
  exact h.trans ((F.le_of_opNorm_le hf y).trans_eq (by rw [hy, mul_one]))

theorem entry_error (hq : Q ∈ Elastic.Rank.SO E) (hd : ‖F-A‖ ≤ d)
    {x y : E} (hx : ‖x‖ = 1) (hy : ‖y‖ = 1) :
    |⟪Q x,F y⟫ - ⟪Q x,A y⟫| ≤ d := by
  rw [← inner_sub_right]
  exact entry_bound hq hd hx hy

theorem determinant_bound (hg : Elastic.Frame.Good K τ (e,f)) (ht : 0 < τ)
    (hq : Q ∈ Elastic.Rank.SO E)
    (phase : (A ∈ Elastic.Rank.SO E ∧ χ = 0) ∨ (A ∈ K ∧ χ = 1))
    (hd : ‖F-A‖ ≤ d) (hf : ‖F‖ ≤ L) (ha : ‖A‖ ≤ L) :
    τ ^ 2 * χ - 4 * (1+L) * d ≤
      (1 - ⟪Q e,F e⟫) * (1 - ⟪Q f,F f⟫) - (-⟪Q e,F f⟫) * (-⟪Q f,F e⟫) := by
  have he : ‖e‖ = 1 := hg.1
  have hf' : ‖f‖ = 1 := hg.2.1
  have hχ : χ = 0 ∨ χ = 1 := phase.imp And.right And.right
  have h0 : 0 ≤ τ * χ := by rcases hχ with h | h <;> rw [h] <;> positivity
  have hqf (x y : ℝ) : τ * χ * (x^2 + y^2) ≤ form Q A e f x y := by
    simpa only [sub_zero] using
      quadratic_bound hg hq phase (F := A) (d := 0) (by simp) x y
  unfold form at hqf
  have hdet := Elastic.Plane.determinant_sign h0 hqf
  rw [show (τ * χ)^2 = τ^2 * χ by rcases hχ with h | h <;> rw [h] <;> ring] at hdet
  refine (sub_le_sub hdet (le_refl (4 * (1 + L) * d))).trans ?_
  apply Elastic.Plane.perturb_det
  · exact (abs_sub _ _).trans (by rw [abs_one]; exact add_le_add le_rfl (entry_bound hq hf he he))
  · rw [abs_neg]
    exact (entry_bound hq hf he hf').trans (le_add_of_nonneg_left zero_le_one)
  · rw [abs_neg]
    exact (entry_bound hq ha hf' he).trans (le_add_of_nonneg_left zero_le_one)
  · exact (abs_sub _ _).trans (by rw [abs_one]; exact add_le_add le_rfl (entry_bound hq ha hf' hf'))
  · rw [show 1 - ⟪Q e,F e⟫ - (1 - ⟪Q e,A e⟫) = -(⟪Q e,F e⟫ - ⟪Q e,A e⟫) by ring, abs_neg]
    exact entry_error hq hd he he
  · rw [show -⟪Q e,F f⟫ - -⟪Q e,A f⟫ = -(⟪Q e,F f⟫ - ⟪Q e,A f⟫) by ring, abs_neg]
    exact entry_error hq hd he hf'
  · rw [show -⟪Q f,F e⟫ - -⟪Q f,A e⟫ = -(⟪Q f,F e⟫ - ⟪Q f,A e⟫) by ring, abs_neg]
    exact entry_error hq hd hf' he
  · rw [show 1 - ⟪Q f,F f⟫ - (1 - ⟪Q f,A f⟫) = -(⟪Q f,F f⟫ - ⟪Q f,A f⟫) by ring, abs_neg]
    exact entry_error hq hd hf' hf'

/-- Sharp tangential bound including the case x=y=0. -/
theorem tangential_bound (hg : Elastic.Frame.Good K τ (e,f))
    (hq : Q ∈ Elastic.Rank.SO E)
    (phase : (A ∈ Elastic.Rank.SO E ∧ χ = 0) ∨ (A ∈ K ∧ χ = 1))
    (hd : ‖F-A‖ ≤ d) (x y : ℝ) :
    (x ^ 2 + y ^ 2) * (τ * χ - d) ≤
      x ^ 2 * (1 - ⟪Q f,F f⟫) + y ^ 2 * (1 - ⟪Q e,F e⟫) -
        x * y * ((-⟪Q e,F f⟫) + (-⟪Q f,F e⟫)) := by
  have h := quadratic_bound hg hq phase hd (-y) x
  unfold form at h
  linarith only [h]

/-- Same lower constant on both tests, with any larger loss coefficient.
    Apply to coordinates x = ⟪z,e⟫, y = ⟪z,f⟫ of a point in the ball. -/
theorem bounds_mono
    (hg : Elastic.Frame.Good K τ (e,f)) (ht : 0 < τ) (ht1 : τ ≤ 1)
    (hq : Q ∈ Elastic.Rank.SO E)
    (phase : (A ∈ Elastic.Rank.SO E ∧ χ = 0) ∨ (A ∈ K ∧ χ = 1))
    (hd : ‖F-A‖ ≤ d) (hf : ‖F‖ ≤ L) (ha : ‖A‖ ≤ L) (hM : 4 * (1+L) ≤ M) (x y : ℝ) :
    τ ^ 2 * χ - M * d ≤
      (1 - ⟪Q e,F e⟫) * (1 - ⟪Q f,F f⟫) - (-⟪Q e,F f⟫) * (-⟪Q f,F e⟫) ∧
    (x ^ 2 + y ^ 2) * (τ ^ 2 * χ - M * d) ≤
      x ^ 2 * (1 - ⟪Q f,F f⟫) + y ^ 2 * (1 - ⟪Q e,F e⟫) -
        x * y * ((-⟪Q e,F f⟫) + (-⟪Q f,F e⟫)) := by
  have hd0 : 0 ≤ d := (norm_nonneg (F-A)).trans hd
  have hL : 0 ≤ L := (norm_nonneg F).trans hf
  have hχ : 0 ≤ χ := by
    rcases phase with ⟨_,h⟩ | ⟨_,h⟩
    · exact h.ge
    · rw [h]; exact zero_le_one
  constructor
  · exact (sub_le_sub_left (mul_le_mul_of_nonneg_right hM hd0) (τ ^ 2 * χ)).trans
      (determinant_bound hg ht hq phase hd hf ha)
  · refine le_trans ?_ (tangential_bound hg hq phase hd x y)
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    exact sub_le_sub (mul_le_mul_of_nonneg_right (by nlinarith : τ ^ 2 ≤ τ) hχ)
      (le_mul_of_one_le_left hd0 (by linarith))

/-- Joint pointwise signs for the two-by-two compression. -/
theorem bounds
    (hg : Elastic.Frame.Good K τ (e,f)) (ht : 0 < τ) (ht1 : τ ≤ 1)
    (hq : Q ∈ Elastic.Rank.SO E)
    (phase : (A ∈ Elastic.Rank.SO E ∧ χ = 0) ∨ (A ∈ K ∧ χ = 1))
    (hd : ‖F-A‖ ≤ d) (hf : ‖F‖ ≤ L) (ha : ‖A‖ ≤ L) (x y : ℝ) :
    τ ^ 2 * χ - 4 * (1+L) * d ≤
      (1 - ⟪Q e,F e⟫) * (1 - ⟪Q f,F f⟫) - (-⟪Q e,F f⟫) * (-⟪Q f,F e⟫) ∧
    (x ^ 2 + y ^ 2) * (τ ^ 2 * χ - 4 * (1+L) * d) ≤
      x ^ 2 * (1 - ⟪Q f,F f⟫) + y ^ 2 * (1 - ⟪Q e,F e⟫) -
        x * y * ((-⟪Q e,F f⟫) + (-⟪Q f,F e⟫)) :=
  bounds_mono hg ht ht1 hq phase hd hf ha le_rfl x y

end Elastic.Sign
