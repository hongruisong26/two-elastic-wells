import ElasticRadialLowerPoint

open MeasureTheory Filter Set Metric Topology Module Elastic.Radial
open Elastic.Rank
open scoped RealInnerProductSpace NNReal ENNReal
noncomputable section
namespace Elastic.RadialTest

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    [Fintype ι] (b : OrthonormalBasis ι ℝ E)
local notation "B" => ball (0:E) 1
local notation "N" => (finrank ℝ E : ℝ)

variable {v : E → E} {L : ℝ≥0}
local notation "U" => μ.restrict (ball (0:E) 1)

theorem column_integrable (hv : LipschitzWith L v) :
    IntegrableOn (fun x => ∑ i, ‖fderiv ℝ v x (b i)‖^2) B μ := by
  let _ : IsFiniteMeasure U :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  apply integrable_finsetSum
  intro i _
  have hm : Measurable (fun x => ‖fderiv ℝ v x (b i)‖ ^ 2) :=
    (measurable_fderiv_apply_const ℝ v (b i)).norm.pow_const _
  refine (integrable_const ((L:ℝ)^2)).mono_nonneg hm.aestronglyMeasurable
    (Eventually.of_forall fun _ => sq_nonneg _) ?_
  filter_upwards with x
  apply pow_le_pow_left₀ (norm_nonneg _)
  exact ((fderiv ℝ v x).le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ hv)
    (b i)).trans_eq (by rw [b.orthonormal.1,mul_one])

theorem cross_integrable (hv : LipschitzWith L v) :
    IntegrableOn (fun x => ⟪fderiv ℝ v x x, v x⟫) B μ := by
  have iv : Integrable v U := (hv.continuous.continuousOn.integrableOn_compact
    (isCompact_closedBall (0:E) 1)).mono_set ball_subset_closedBall
  have hi : Measurable (fun x => fderiv ℝ v x x) := by
    have hc : Continuous (fun z : (E →L[ℝ] E) × E => z.1 z.2) := by fun_prop
    exact hc.measurable.comp ((measurable_fderiv ℝ v).prodMk measurable_id)
  have hm : Measurable (fun x => ⟪fderiv ℝ v x x,v x⟫) :=
    (show Continuous (fun z : E × E => ⟪z.1,z.2⟫) from continuous_fst.inner continuous_snd).measurable.comp
      (hi.prodMk hv.continuous.measurable)
  refine (iv.norm.const_mul (L:ℝ)).mono' hm.aestronglyMeasurable ?_
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  rw [mem_ball,dist_zero_right] at hx
  rw [Real.norm_eq_abs]
  refine (abs_real_inner_le_norm _ _).trans (mul_le_mul_of_nonneg_right ?_ (norm_nonneg _))
  exact ((fderiv ℝ v x).le_of_opNorm_le (norm_fderiv_le_of_lipschitz ℝ hv) x).trans
    (mul_le_of_le_one_right L.coe_nonneg hx.le)

theorem cost_integrable (hv : LipschitzWith L v) :
    IntegrableOn (fun x => (1 - ‖x‖^2) * (∑ i, ‖fderiv ℝ v x (b i)‖^2) -
      2 * ⟪fderiv ℝ v x x, v x⟫) B μ := by
  have hi := column_integrable μ b hv
  have ih : IntegrableOn (fun x => (1 - ‖x‖^2) * (∑ i, ‖fderiv ℝ v x (b i)‖^2)) B μ := by
    refine hi.bdd_mul (c := 1)
      (show Continuous (fun x : E => 1 - ‖x‖^2) by fun_prop).aestronglyMeasurable ?_
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [mem_ball,dist_zero_right] at hx
    rw [Real.norm_eq_abs,abs_le]
    constructor <;> nlinarith [norm_nonneg x]
  exact ih.sub ((cross_integrable μ hv).const_mul _)

end Elastic.RadialTest
