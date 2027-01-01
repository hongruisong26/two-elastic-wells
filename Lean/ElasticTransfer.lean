import ElasticMoment
open MeasureTheory
noncomputable section
namespace Elastic.Analysis

variable {E Ω Y : Type*} [NormedAddCommGroup E] [NormedAddCommGroup Y]
    [MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem integrable_norm2 {g : Ω → E} (hg : MemLp g 2 μ) :
    Integrable (fun x => ‖g x‖ ^ 2) μ :=
  MemLp.integrable_norm_pow' (p := 2) (by simpa using hg)

private theorem sum_sq {f g : Ω → E} (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) :
    (∫ x, ‖f x - g x‖ ^ 2 ∂μ) ≤
      2 * (∫ x, ‖f x‖ ^ 2 ∂μ) + 2 * ∫ x, ‖g x‖ ^ 2 ∂μ := by
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add
    ((integrable_norm2 hf).const_mul _) ((integrable_norm2 hg).const_mul _)]
  apply integral_mono
  · exact integrable_norm2 (hf.sub hg)
  · exact ((integrable_norm2 hf).const_mul _).add ((integrable_norm2 hg).const_mul _)
  · intro x
    exact (pow_le_pow_left₀ (norm_nonneg _) (norm_sub_le _ _) 2).trans
      (by nlinarith [sq_nonneg (‖f x‖ - ‖g x‖)])

/-- Variance to the rotation selected by displacement.  The gradient values
    live in E, the two displacement errors in Y.  Here r=f-Rx and q=f-Qx. -/
theorem rotation_transfer {F : Ω → E} {d : Ω → ℝ} {q r : Ω → Y}
    {A R Q : E} {a C H P : ℝ}
    (ha : 0 < a) (hp : 0 ≤ P)
    (hf : MemLp F 2 μ) (hd : Integrable d μ) (hq : MemLp q 2 μ) (hr : MemLp r 2 μ)
    (bd : ∀ᵐ x ∂μ, d x ^ 2 ≤ C * d x)
    (nearest : ∀ᵐ x ∂μ, ‖A - R‖ ≤ ‖F x - A‖ + d x)
    (variance : (∫ x, ‖F x - A‖ ^ 2 ∂μ) ≤ H * ∫ x, d x ∂μ)
    (poincare : (∫ x, ‖r x‖ ^ 2 ∂μ) ≤ P * ∫ x, ‖F x - R‖ ^ 2 ∂μ)
    (best : (∫ x, ‖q x‖ ^ 2 ∂μ) ≤ ∫ x, ‖r x‖ ^ 2 ∂μ)
    (cov : a * ‖R - Q‖ ^ 2 = ∫ x, ‖q x - r x‖ ^ 2 ∂μ) :
    (∫ x, ‖F x - Q‖ ^ 2 ∂μ) ≤
       (2 + 8 * P / a) * (8 * H + 2 * C) * (∫ x, d x ∂μ) := by
  have hfA : MemLp (fun x => F x - A) 2 μ := hf.sub (memLp_const A)
  have hfR : MemLp (fun x => F x - R) 2 μ := hf.sub (memLp_const R)
  have hR : (∫ x, ‖F x - R‖ ^ 2 ∂μ) ≤ (8 * H + 2 * C) * (∫ x, d x ∂μ) := by
    have h : (∫ x, ‖F x - R‖ ^ 2 ∂μ) ≤
        ∫ x, 8 * ‖F x - A‖ ^ 2 + (2 * C) * d x ∂μ := by
      apply integral_mono_ae (integrable_norm2 hfR)
      · exact ((integrable_norm2 hfA).const_mul _).add (hd.const_mul _)
      · filter_upwards [nearest, bd] with x hx hdx
        have h₁ : ‖F x - R‖ ≤ 2 * ‖F x - A‖ + d x := by
          have h₂ := norm_add_le (F x - A) (A - R)
          rw [sub_add_sub_cancel] at h₂
          linarith
        exact (pow_le_pow_left₀ (norm_nonneg _) h₁ 2).trans
          (by nlinarith [sq_nonneg (2 * ‖F x - A‖ - d x)])
    rw [integral_add ((integrable_norm2 hfA).const_mul _) (hd.const_mul _),
      integral_const_mul, integral_const_mul] at h
    linarith
  have hdiff : a * ‖Q - R‖ ^ 2 ≤ 4 * P * (∫ x, ‖F x - R‖ ^ 2 ∂μ) := by
    rw [norm_sub_rev, cov]
    linarith [sum_sq hq hr]
  have hqR : MemLp (fun _ : Ω => Q - R) 2 μ := memLp_const _
  have ht := sum_sq hfR hqR
  simp only [sub_sub_sub_cancel_right, integral_const, probReal_univ, one_smul] at ht
  refine ht.trans ?_
  calc
    _ ≤ (2 + 8 * P / a) * (∫ x, ‖F x - R‖ ^ 2 ∂μ) := by
      field_simp
      linarith
    _ ≤ _ := (mul_le_mul_of_nonneg_left hR (by positivity : 0 ≤ 2 + 8 * P / a)).trans_eq
      (by ring)


/-- Remove a constant energy n using the zero mean of q and convert the
    signed moment estimate into an L² variance bound. -/
theorem moment_to_variance {F K : Ω → E} {d q : Ω → ℝ} {A : E} {n l C : ℝ}
    (hl : 0 < l) (hf : MemLp F 2 μ) (hk : MemLp K 2 μ) (hd : Integrable d μ)
    (hq : Integrable q μ) (hb : ∀ᵐ x ∂μ, ‖q x‖ ≤ 1) (hz : (∫ x, q x ∂μ) = 0)
    (bounded : ∀ᵐ x ∂μ, |‖F x‖ ^ 2 - n| + ‖K x‖ + ‖K x‖ ^ 2 ≤ C * d x)
    (moment : l / 2 * (∫ x, ‖F x - A‖ ^ 2 ∂μ) ≤
      (∫ x, q x * ‖F x‖ ^ 2 ∂μ) + 2 * ‖A‖ * (∫ x, ‖K x‖ ∂μ) +
      (1 + 2 / l + l / 2) * (∫ x, ‖K x‖ ^ 2 ∂μ)) :
    (∫ x, ‖F x - A‖ ^ 2 ∂μ) ≤
      ((1 + 2 * ‖A‖ + (1 + 2 / l + l / 2)) * C / (l / 2)) * ∫ x, d x ∂μ := by
  have ih : Integrable (fun x => q x * ‖F x‖ ^ 2) μ :=
    (integrable_norm2 hf).bdd_mul hq.aestronglyMeasurable hb
  have h₁ : (∫ x, q x * ‖F x‖ ^ 2 ∂μ) ≤ C * ∫ x, d x ∂μ := by
    have h : (∫ x, q x * ‖F x‖ ^ 2 - q x * n ∂μ) ≤ ∫ x, C * d x ∂μ := by
      apply integral_mono_ae
      · exact ih.sub (hq.mul_const n)
      · exact hd.const_mul C
      · filter_upwards [hb, bounded] with x hx he
        change q x * ‖F x‖ ^ 2 - q x * n ≤ C * d x
        rw [← mul_sub]
        refine (le_abs_self _).trans ?_
        rw [abs_mul]
        rw [Real.norm_eq_abs] at hx
        exact (mul_le_of_le_one_left (abs_nonneg _) hx).trans
          (by linarith [norm_nonneg (K x), sq_nonneg ‖K x‖])
    rw [integral_sub ih (hq.mul_const n), integral_mul_const, hz, zero_mul, sub_zero,
      integral_const_mul] at h
    exact h
  have h₂ : (∫ x, ‖K x‖ ∂μ) ≤ C * ∫ x, d x ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono_ae (hk.integrable (by norm_num)).norm (hd.const_mul C)
    filter_upwards [bounded] with x h
    change ‖K x‖ ≤ C * d x
    linarith [abs_nonneg (‖F x‖ ^ 2 - n), sq_nonneg ‖K x‖]
  have h₃ : (∫ x, ‖K x‖ ^ 2 ∂μ) ≤ C * ∫ x, d x ∂μ := by
    rw [← integral_const_mul]
    apply integral_mono_ae (integrable_norm2 hk) (hd.const_mul C)
    filter_upwards [bounded] with x h
    change ‖K x‖ ^ 2 ≤ C * d x
    linarith [abs_nonneg (‖F x‖ ^ 2 - n), norm_nonneg (K x)]
  rw [div_mul_eq_mul_div, le_div_iff₀ (by positivity), mul_comm _ (l / 2)]
  exact moment.trans ((add_le_add (add_le_add h₁
    (mul_le_mul_of_nonneg_left h₂ (by positivity : 0 ≤ 2 * ‖A‖)))
    (mul_le_mul_of_nonneg_left h₃ (by positivity : 0 ≤ 1 + 2 / l + l / 2))).trans_eq (by ring))

/-- Integral consequence of the quadratic defect identity for the symmetric derivative. -/
theorem symmetric_control {F : Ω → E} {s d : Ω → ℝ} {Q : E} {C H : ℝ}
    (hf : MemLp F 2 μ) (hd : Integrable d μ) (hs : Integrable s μ)
    (pointwise : ∀ᵐ x ∂μ, 2 * s x ≤ ‖F x - Q‖ ^ 2 + C * d x)
    (grad : (∫ x, ‖F x - Q‖ ^ 2 ∂μ) ≤ H * ∫ x, d x ∂μ) :
    (∫ x, s x ∂μ) ≤ (H + C) / 2 * ∫ x, d x ∂μ := by
  have hQ : MemLp (fun x => F x - Q) 2 μ := hf.sub (memLp_const Q)
  have h : (∫ x, 2 * s x ∂μ) ≤ ∫ x, ‖F x - Q‖ ^ 2 + C * d x ∂μ := by
    apply integral_mono_ae (hs.const_mul 2)
    · exact (integrable_norm2 hQ).add (hd.const_mul C)
    · exact pointwise
  rw [integral_const_mul, integral_add (integrable_norm2 hQ) (hd.const_mul C), integral_const_mul] at h
  linarith
end Elastic.Analysis
