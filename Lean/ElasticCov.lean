import Mathlib.MeasureTheory.Measure.Haar.Unique
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap
import Mathlib.Analysis.InnerProductSpace.Projection.Reflection
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! Covariance of an open unit ball with an arbitrary additive Haar measure. -/
noncomputable section
namespace Elastic.Covariance
open MeasureTheory Measure Filter Set Metric Module
open scoped ENNReal Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]
local notation "B" => ball (0:E) 1

theorem preserve (R : E ≃ₗᵢ[ℝ] E) : Measure.map R μ = μ := by
  rw [Measure.isAddLeftInvariant_eq_smul μ volume,
    Measure.map_smul _ R.continuous.measurable.aemeasurable, R.measurePreserving.map_eq]

theorem rotate {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] (R : E ≃ₗᵢ[ℝ] E)
    (f : E → Y) : (∫ x in B, f (R x) ∂μ) = ∫ x in B, f x ∂μ := by
  have hb : R ⁻¹' B = B := by
    ext x
    simp only [Set.mem_preimage,mem_ball,dist_zero_right,R.norm_map]
  have h : (∫ x in B, f x ∂Measure.map R μ) =
      ∫ x in R ⁻¹' B, f (R x) ∂μ := setIntegral_map_equiv R.toMeasurableEquiv f B
  rwa [hb,preserve μ R,eq_comm] at h

theorem center : (∫ x in B, x ∂μ) = 0 := by
  have hn : (∫ x in B, -x ∂μ) = ∫ x in B, x ∂μ :=
    rotate μ (LinearIsometryEquiv.neg ℝ) (fun x => x)
  rw [integral_neg] at hn
  apply smul_right_injective E (by norm_num : (2:ℝ) ≠ 0)
  dsimp only
  rw [two_smul,smul_zero,← neg_eq_iff_add_eq_zero]
  exact hn

theorem integral_sq_pos {u : E} (hu : ‖u‖ = 1) :
    0 < ∫ x in B, ⟪x,u⟫ ^ 2 ∂μ := by
  have hc : Continuous (fun x : E => ⟪x,u⟫ ^ 2) := by fun_prop
  have hi : IntegrableOn (fun x : E => ⟪x,u⟫ ^ 2) B μ :=
    (hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  apply (setIntegral_pos_iff_support_of_nonneg_ae
    (Eventually.of_forall fun _ => sq_nonneg _) hi).mpr
  apply (hc.isOpen_support.inter isOpen_ball).measure_pos μ
  refine ⟨((1:ℝ)/2) • u,?_,?_⟩
  · change ⟪((1:ℝ)/2) • u,u⟫ ^ 2 ≠ 0
    rw [real_inner_smul_left, real_inner_self_eq_norm_sq,hu]
    norm_num
  · rw [mem_ball,dist_zero_right,norm_smul,hu]
    norm_num

theorem integral_sq {u : E} (hu : ‖u‖ = 1) (e : E) :
    (∫ x in B, ⟪x,e⟫ ^ 2 ∂μ) = (∫ x in B, ⟪x,u⟫ ^ 2 ∂μ) * ‖e‖ ^ 2 := by
  let R := (ℝ ∙ (e - ‖e‖ • u))ᗮ.reflection
  have he : R e = ‖e‖ • u := Submodule.reflection_sub (by
    rw [norm_smul,Real.norm_of_nonneg (norm_nonneg _),hu,mul_one])
  calc
    _ = ∫ x in B, ⟪R x,R e⟫ ^ 2 ∂μ := by simp only [R.inner_map_map]
    _ = ∫ x in B, ⟪x,R e⟫ ^ 2 ∂μ := rotate μ R (fun x => ⟪x,R e⟫ ^ 2)
    _ = _ := by
      simp only [he,real_inner_smul_right,mul_pow,integral_const_mul]
      rw [mul_comm]

theorem covariance {c : ℝ} (h : ∀ e : E, (∫ x in B, ⟪x,e⟫ ^ 2 ∂μ) = c * ‖e‖ ^ 2)
    (e f : E) : (∫ x in B, ⟪x,e⟫ * ⟪x,f⟫ ∂μ) = c * ⟪e,f⟫ := by
  have hi (g : E → ℝ) (hg : Continuous g) : IntegrableOn g B μ :=
    (hg.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
      ball_subset_closedBall
  have he := hi (fun x => ⟪x,e⟫ ^ 2) (by fun_prop)
  have hf := hi (fun x => ⟪x,f⟫ ^ 2) (by fun_prop)
  have hm := hi (fun x => 2 * (⟪x,e⟫ * ⟪x,f⟫)) (by fun_prop)
  have hp (x : E) : ⟪x,e + f⟫ ^ 2 = ⟪x,e⟫ ^ 2 + ⟪x,f⟫ ^ 2 +
      2 * (⟪x,e⟫ * ⟪x,f⟫) := by rw [inner_add_right]; ring
  have hs := h (e+f)
  simp only [hp] at hs
  have hsum := hi (fun x => ⟪x,e⟫ ^ 2 + ⟪x,f⟫ ^ 2) (by fun_prop)
  rw [integral_add hsum hm, integral_add he hf, integral_const_mul,h e,h f,
    norm_add_sq_real] at hs
  linarith only [hs]

variable [Nontrivial E]

theorem isotropy : ∃ c : ℝ, 0 < c ∧
    ∀ e f : E, (∫ x in B, ⟪x,e⟫ * ⟪x,f⟫ ∂μ) = c * ⟪e,f⟫ := by
  obtain ⟨u,hu⟩ := exists_norm_eq E (by norm_num : (0:ℝ) ≤ 1)
  exact ⟨_,integral_sq_pos μ hu,covariance μ (integral_sq μ hu)⟩

/-- The same covariance constant gives a lower bound for the energy of
a linear map, in the operator norm, by testing the map's adjoint. -/
theorem lower : ∃ c : ℝ, 0 < c ∧
    ∀ A : E →L[ℝ] E, c * ‖A‖ ^ 2 ≤ ∫ x in B, ‖A x‖ ^ 2 ∂μ := by
  obtain ⟨c,hc,h⟩ := isotropy μ
  refine ⟨c,hc,?_⟩
  intro A
  let I := ∫ x in B, ‖A x‖ ^ 2 ∂μ
  have hI : 0 ≤ I := integral_nonneg fun _ => sq_nonneg _
  have hI' : 0 ≤ I / c := div_nonneg hI hc.le
  have hi : IntegrableOn (fun x => ‖A x‖ ^ 2) B μ :=
    ((A.continuous.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  let T := ContinuousLinearMap.adjoint A
  have hp (y : E) : c * ‖T y‖ ^ 2 ≤ I * ‖y‖ ^ 2 := by
    rw [← real_inner_self_eq_norm_sq,← h]
    unfold I
    rw [← integral_mul_const]
    apply integral_mono_of_nonneg (Eventually.of_forall fun x => mul_self_nonneg _)
      (hi.mul_const _)
    filter_upwards with x
    change ⟪x,T y⟫ * ⟪x,T y⟫ ≤ ‖A x‖ ^ 2 * ‖y‖ ^ 2
    rw [← sq,← mul_pow,← sq_abs,ContinuousLinearMap.adjoint_inner_right]
    exact pow_le_pow_left₀ (abs_nonneg _) (abs_real_inner_le_norm _ _) 2
  have hT : ‖T‖ ≤ Real.sqrt (I / c) := by
    apply T.opNorm_le_bound (Real.sqrt_nonneg _)
    intro y
    apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (Real.sqrt_nonneg _) (norm_nonneg _))).mp
    rw [mul_pow, Real.sq_sqrt hI',div_mul_eq_mul_div,le_div_iff₀ hc,mul_comm]
    exact hp y
  have hA : ‖A‖ ≤ Real.sqrt (I / c) :=
    (ContinuousLinearMap.adjoint.norm_map A).symm.le.trans hT
  have hs := pow_le_pow_left₀ (norm_nonneg _) hA 2
  rw [Real.sq_sqrt hI',le_div_iff₀ hc,mul_comm] at hs
  exact hs

end Elastic.Covariance
