import ElasticCovExact
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.MeasureTheory.Integral.Average

/-! The smooth example on the three-dimensional ball: averaging the
gradient does not commute with taking its upper-left two-by-two minor. -/
noncomputable section
namespace Elastic.Covariance
open MeasureTheory Measure Metric Module
open scoped RealInnerProductSpace ContDiff

local notation "V" => EuclideanSpace ℝ (Fin 3)
local notation "B" => ball (0:V) 1

def axis3 (i : Fin 3) : V := EuclideanSpace.single i 1

def exampleMap (x : V) : V :=
  (x 0 * x 0 * (2:ℝ)⁻¹) • axis3 0 + (x 0 * x 1) • axis3 1

def upperLeft (A : V →L[ℝ] V) : ℝ :=
  (A (axis3 0)) 0 * (A (axis3 1)) 1 - (A (axis3 1)) 0 * (A (axis3 0)) 1

theorem example_coordinates (x : V) : exampleMap x 0 = (x 0)^2 / 2 ∧
    exampleMap x 1 = x 0 * x 1 ∧ exampleMap x 2 = 0 := by
  simp [exampleMap,axis3,EuclideanSpace.single,pow_two,div_eq_mul_inv]

theorem example_smooth : ContDiff ℝ ∞ exampleMap := by
  have hp (i : Fin 3) : ContDiff ℝ ∞ (fun x : V => x i) :=
    (EuclideanSpace.proj i : V →L[ℝ] ℝ).contDiff
  exact (((hp 0).mul (hp 0) |>.mul contDiff_const).smul contDiff_const).add
    (((hp 0).mul (hp 1)).smul contDiff_const)

set_option maxHeartbeats 600000 in
theorem example_derivative (x h : V) :
    fderiv ℝ exampleMap x h =
      (x 0 * h 0) • axis3 0 + (x 0 * h 1 + x 1 * h 0) • axis3 1 := by
  have hp (i : Fin 3) : HasFDerivAt (fun y : V => y i) (EuclideanSpace.proj i : V →L[ℝ] ℝ) x :=
    (EuclideanSpace.proj i : V →L[ℝ] ℝ).hasFDerivAt
  have he := ((((hp 0).mul (hp 0)).mul_const ((2:ℝ)⁻¹)).smul_const (axis3 0)).add
    (((hp 0).mul (hp 1)).smul_const (axis3 1))
  have hh := congrArg (fun L : V →L[ℝ] V => L h) he.fderiv
  simp only [add_apply,ContinuousLinearMap.smulRight_apply,
    smul_apply,smul_eq_mul,EuclideanSpace.coe_proj] at hh
  rw [show (2:ℝ)⁻¹ * (x 0 * h 0 + x 0 * h 0) = x 0 * h 0 by ring] at hh
  exact hh

theorem example_minor (x : V) : upperLeft (fderiv ℝ exampleMap x) = x 0 * x 0 := by
  simp [upperLeft,example_derivative,axis3,EuclideanSpace.single]

variable (μ : Measure V) [Measure.IsAddHaarMeasure μ]

theorem example_integrable : IntegrableOn (fderiv ℝ exampleMap) B μ ∧
    IntegrableOn (fun x => upperLeft (fderiv ℝ exampleMap x)) B μ := by
  have hc : Continuous (fderiv ℝ exampleMap) :=
    example_smooth.continuous_fderiv (by simp)
  have hm : Continuous (fun x => upperLeft (fderiv ℝ exampleMap x)) := by
    simp only [example_minor]
    fun_prop
  exact ⟨(hc.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
    ball_subset_closedBall, (hm.continuousOn.integrableOn_compact
    (isCompact_closedBall _ _)).mono_set ball_subset_closedBall⟩

theorem example_mean_gradient : (⨍ x in B, fderiv ℝ exampleMap x ∂μ) = 0 := by
  have ho : (fun x : V => fderiv ℝ exampleMap (-x)) = fun x => -fderiv ℝ exampleMap x := by
    funext x
    ext h : 1
    rw [_root_.neg_apply,example_derivative,example_derivative]
    simp only [PiLp.neg_apply,neg_mul,neg_smul,← neg_add]
  have hn : (∫ x in B, fderiv ℝ exampleMap (-x) ∂μ) = ∫ x in B, fderiv ℝ exampleMap x ∂μ :=
    rotate μ (LinearIsometryEquiv.neg ℝ) (fderiv ℝ exampleMap)
  rw [ho,integral_neg] at hn
  have hz : (∫ x in B, fderiv ℝ exampleMap x ∂μ) = 0 := by
    apply smul_right_injective (V →L[ℝ] V) (by norm_num : (2:ℝ) ≠ 0)
    dsimp only
    rw [two_smul,smul_zero,← neg_eq_iff_add_eq_zero]
    exact hn
  rw [setAverage_eq,hz,smul_zero]

theorem example_mean_minor :
    (⨍ x in B, upperLeft (fderiv ℝ exampleMap x) ∂μ) = 1/5 := by
  have hp : 0 < μ.real B :=
    ENNReal.toReal_pos (measure_ball_pos _ _ zero_lt_one).ne' measure_ball_lt_top.ne
  have he := exact_isotropy μ (axis3 0) (axis3 0)
  simp only [axis3,EuclideanSpace.inner_single_right,starRingEnd_apply,star_trivial,
    one_mul,finrank_euclideanSpace_fin] at he
  simp [EuclideanSpace.single] at he
  simp only [setAverage_eq,example_minor,smul_eq_mul,he]
  field_simp
  ring

theorem example_failure : (⨍ x in B, upperLeft (fderiv ℝ exampleMap x) ∂μ) ≠
    upperLeft (⨍ x in B, fderiv ℝ exampleMap x ∂μ) := by
  rw [example_mean_minor,example_mean_gradient]
  norm_num [upperLeft]

/-- The claim on the three-dimensional Euclidean unit ball, for Lebesgue
measure. Both integrability and the classical derivatives are verified. -/
theorem smooth_example : ContDiff ℝ ∞ exampleMap ∧
    IntegrableOn (fderiv ℝ exampleMap) B volume ∧
    IntegrableOn (fun x => upperLeft (fderiv ℝ exampleMap x)) B volume ∧
    (⨍ x in B, fderiv ℝ exampleMap x) = 0 ∧
    (⨍ x in B, upperLeft (fderiv ℝ exampleMap x)) = 1/5 ∧
    (⨍ x in B, upperLeft (fderiv ℝ exampleMap x)) ≠
      upperLeft (⨍ x in B, fderiv ℝ exampleMap x) :=
  ⟨example_smooth, (example_integrable volume).1, (example_integrable volume).2,
    example_mean_gradient volume, example_mean_minor volume, example_failure volume⟩

end Elastic.Covariance
