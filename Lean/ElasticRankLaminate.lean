import ElasticRankWeak
import Mathlib.Analysis.Calculus.Deriv.Mul

/-! Actual Fréchet derivatives on each hyperplane outside a null set of heights. -/
noncomputable section
namespace Elastic.Rank
open MeasureTheory Set Filter
open scoped Topology RealInnerProductSpace
variable {θ : ℝ}

def profile (θ : ℝ) (j : ℕ) (t : ℝ) := θ*t + ∫ s in (0:ℝ)..t, pulse θ (j*s)

theorem profile_scaled (θ : ℝ) {j : ℕ} (hj : 0 < j) (t : ℝ) :
    profile θ j t = θ*t + (j:ℝ)⁻¹ * tooth θ (j*t) := by
  have hj' : (j:ℝ) ≠ 0 := by positivity
  rw [profile,intervalIntegral.integral_comp_mul_left _ hj',mul_zero,smul_eq_mul,tooth]

theorem profile_derivative (h0 : 0 < θ) (h1 : θ < 1) (j : ℕ) :
    ∀ᵐ t : ℝ, HasDerivAt (profile θ j) (if Int.fract (j*t) < θ then 1 else 0) t := by
  have hi : LocallyIntegrable (fun s : ℝ => pulse θ (j*s)) volume := by
    intro x
    exact ⟨Ioc (x-1) (x+1), Ioc_mem_nhds (by linarith) (by linarith),
      (pulse_integrable h0 h1 j (x-1) (x+1)).1⟩
  filter_upwards [LocallyIntegrable.ae_hasDerivAt_integral hi] with t ht
  have he := ((hasDerivAt_id' t).const_mul θ).add (ht 0)
  have hval : θ * 1 + pulse θ (j*t) = if Int.fract (j*t) < θ then 1 else 0 := by
    unfold pulse
    split <;> ring
  rw [hval] at he
  exact he

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def laminate (G : E →L[ℝ] E) (a e : E) (θ : ℝ) (j : ℕ) (x : E) :=
  G x + profile θ j ⟪e,x⟫ • a

theorem laminate_derivative (h0 : 0 < θ) (h1 : θ < 1) (j : ℕ)
    (F G : E →L[ℝ] E) (a e : E) (hd : ∀ x : E, F x - G x = ⟪e,x⟫ • a) :
    ∀ᵐ t : ℝ, ∀ x : E, ⟪e,x⟫ = t →
      HasFDerivAt (laminate G a e θ j) (if Int.fract (j*t) < θ then F else G) x := by
  filter_upwards [profile_derivative h0 h1 j] with t ht
  intro x hx
  have hc := ht.comp_hasFDerivAt_of_eq x (innerSL ℝ e).hasFDerivAt hx.symm
  have hh := (G.hasFDerivAt (x := x)).add (hc.smul_const a)
  have he : G + (((if Int.fract (j*t) < θ then (1:ℝ) else 0) • innerSL ℝ e).smulRight a) =
      if Int.fract (j*t) < θ then F else G := by
    split
    · ext y
      simp only [one_smul,add_apply,ContinuousLinearMap.smulRight_apply,
        innerSL_apply_apply,← hd]
      abel
    · simp
  rw [he] at hh
  exact hh

theorem laminate_gradient_average (h0 : 0 < θ) (h1 : θ < 1)
    (F G : E →L[ℝ] E) (a e : E) (he : ‖e‖ = 1)
    (hd : ∀ x : E, F x - G x = ⟪e,x⟫ • a) (φ : (E →L[ℝ] E) → ℝ)
    {g : ℝ → ℝ} (hg : Integrable g unitMeasure) :
    Tendsto (fun j : ℕ => ∫ t, φ (fderiv ℝ (laminate G a e θ j) (t • e)) * g t ∂unitMeasure)
      atTop (𝓝 ((θ * φ F + (1-θ) * φ G) * ∫ t, g t ∂unitMeasure)) := by
  refine (alternating_test F G φ h0 h1 hg).congr' (Eventually.of_forall ?_)
  intro j
  apply integral_congr_ae
  have hd' := ae_restrict_of_ae (s := Ioc (0:ℝ) 1) (laminate_derivative h0 h1 j F G a e hd)
  filter_upwards [hd'] with t ht
  have hx : ⟪e,t • e⟫ = t := by rw [real_inner_smul_right,real_inner_self_eq_norm_sq,he]; ring
  rw [(ht _ hx).fderiv]

theorem profile_lipschitz (h0 : 0 < θ) (h1 : θ < 1) (j : ℕ) (x y : ℝ) :
    ‖profile θ j x - profile θ j y‖ ≤ 2 * ‖x-y‖ := by
  unfold profile
  rw [add_sub_add_comm, ← mul_sub,
    intervalIntegral.integral_interval_sub_left (pulse_integrable h0 h1 j 0 x)
    (pulse_integrable h0 h1 j 0 y)]
  apply (norm_add_le _ _).trans
  rw [norm_mul,Real.norm_eq_abs,abs_of_pos h0]
  have h := intervalIntegral.norm_integral_le_of_norm_le_const (a := y) (b := x)
    (f := fun t : ℝ => pulse θ (j*t)) (C := 1) (fun t _ => pulse_bound h0 h1 _)
  rw [one_mul,← Real.norm_eq_abs] at h
  linarith [mul_le_of_le_one_left (norm_nonneg (x-y)) h1.le]

theorem laminate_lipschitz (h0 : 0 < θ) (h1 : θ < 1) (j : ℕ) (G : E →L[ℝ] E)
    (a e : E) (he : ‖e‖ = 1) (x y : E) :
    ‖laminate G a e θ j x - laminate G a e θ j y‖ ≤ (‖G‖ + 2*‖a‖) * ‖x-y‖ := by
  unfold laminate
  rw [add_sub_add_comm, ← map_sub, ← sub_smul, add_mul]
  apply (norm_add_le _ _).trans
  apply add_le_add (G.le_opNorm _)
  rw [norm_smul, mul_right_comm (2:ℝ)]
  apply mul_le_mul_of_nonneg_right _ (norm_nonneg _)
  apply (profile_lipschitz h0 h1 j _ _).trans
  rw [← inner_sub_right]
  have hb := norm_inner_le_norm (𝕜 := ℝ) e (x-y)
  rw [he, one_mul] at hb
  exact mul_le_mul_of_nonneg_left hb (by norm_num)

end Elastic.Rank
