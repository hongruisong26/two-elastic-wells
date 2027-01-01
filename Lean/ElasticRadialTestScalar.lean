import ElasticRadialTestSum
import ElasticRadialTestWeight

open MeasureTheory Filter Set Metric Topology Module Elastic.Radial
open scoped RealInnerProductSpace NNReal ENNReal
noncomputable section
namespace Elastic.RadialTest

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    [Fintype ι] (b : OrthonormalBasis ι ℝ E)
local notation "B" => ball (0:E) 1
local notation "N" => (finrank ℝ E : ℝ)

/-- Testing against all coordinate functions in turn and summing. The
    result holds for any direction e, including e = 0. -/
theorem scalar_field {u : E → ℝ} {C : ℝ≥0} (hu : LipschitzWith C u) (e : E) :
    (∫ x in B, (2 * ⟪x,e⟫) * fderiv ℝ u x x -
        (1 - ‖x‖ ^ 2) * fderiv ℝ u x e ∂μ) =
      2 * (∫ x in B, fderiv ℝ u x e ∂μ) -
        (N+2) * (∫ x in B, (1 - ‖x‖ ^ 2) * fderiv ℝ u x e ∂μ) := by
  let b := stdOrthonormalBasis ℝ E
  let T := Fin (finrank ℝ E)
  let D := fun x => fderiv ℝ u x e
  let W := fun x => (1 - ‖x‖ ^ 2) * D x
  let L := fun (j : T) x => weight 1 x * det (innerSL ℝ (b j)) u e (b j) x
  let R := fun (j : T) x => edge 1 x * innerSL ℝ (b j) x * spin u e (b j) x
  let ν := μ.restrict B
  let _ : IsFiniteMeasure ν :=
    ⟨by unfold ν; rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have iD : Integrable D ν :=
    (integrable_const ((C:ℝ) * ‖e‖)).mono'
      (measurable_fderiv_apply_const ℝ u e).aestronglyMeasurable
      (Eventually.of_forall fun x => by
        rw [Real.norm_eq_abs]
        exact deriv_le hu e x)
  have iW : Integrable W ν := by
    refine iD.bdd_mul (c := 1)
      (show Continuous (fun x : E => 1 - ‖x‖^2) by fun_prop).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [mem_ball,dist_zero_right] at hx
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> nlinarith [norm_nonneg x]
  have iL (j : T) : Integrable (L j) ν :=
    det_int μ (innerSL ℝ (b j)).lipschitzWith hu e (b j) 1
  have pair (j : T) : Integrable (R j) ν ∧ (∫ x, L j x ∂ν) = ∫ x, R j x ∂ν :=
    radial_minor μ (innerSL ℝ (b j)).lipschitzWith hu e (b j) 1
  let F := fun x => ∑ j : T, (R j x - L j x)
  have iF : Integrable F ν := integrable_finsetSum _ (fun j _ => (pair j).1.sub (iL j))
  have hF : (∫ x, F x ∂ν) = 0 := by
    unfold F
    rw [integral_finsetSum (f := fun j x => R j x - L j x) _ (fun j _ => (pair j).1.sub (iL j))]
    exact Finset.sum_eq_zero fun j _ => by
      rw [integral_sub (pair j).1 (iL j),(pair j).2,sub_self]
  have eq : (fun x => (2 * ⟪x,e⟫) * fderiv ℝ u x x -
      (1 - ‖x‖ ^ 2) * fderiv ℝ u x e) =ᵐ[ν]
      fun x => F x + (2 * D x - (N+2) * W x) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [mem_ball,dist_zero_right] at hx
    unfold F L R W D
    rw [Finset.sum_sub_distrib,sum_spin b,sum_det b,weight_in 1 hx.le,pow_one]
    ring
  have iw : Integrable (fun x => 2*D x - (N+2)*W x) ν :=
    (iD.const_mul _).sub (iW.const_mul _)
  rw [integral_congr_ae eq,integral_add iF iw,
    hF,zero_add,integral_sub (iD.const_mul _) (iW.const_mul _),
    integral_const_mul,integral_const_mul]

end Elastic.RadialTest
