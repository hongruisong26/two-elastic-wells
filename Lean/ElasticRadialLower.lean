import ElasticRadialLowerIntegral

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

variable [Nontrivial E]

/-- Lower bound for the squared displacement obtained by testing against
    the map itself. Haar mass is arbitrary. The sole input is the supplied
    upper bound on the scalar integral. -/
theorem lower {v : E → E} {L : ℝ≥0} {d : ℝ} (hv : LipschitzWith L v)
    (h : (∫ x in B, (1 - ‖x‖^2) * (∑ i, ‖fderiv ℝ v x (b i)‖^2) -
        2 * ⟪fderiv ℝ v x x, v x⟫ ∂μ) ≤ d) :
    (∫ x in B, ‖x‖^2 ∂μ) ≤ (∫ x in B, ‖v x‖^2 ∂μ) +
      (d + (N+1)*((L:ℝ)+1)*(∫ x in B, infDist (fderiv ℝ v x) (SO E) ∂μ)) := by
  let _ : IsFiniteMeasure (μ.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  let c := (N+1)*((L:ℝ)+1)
  have ix : IntegrableOn (fun x : E => ‖x‖ ^ 2) B μ :=
    ((continuous_id.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0:E) 1)).mono_set ball_subset_closedBall
  have iv : IntegrableOn (fun x => ‖v x‖ ^ 2) B μ :=
    ((hv.continuous.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0:E) 1)).mono_set ball_subset_closedBall
  have ia : IntegrableOn (fun x : E => N - (N+1)*‖x‖^2) B μ :=
    (integrable_const N).sub (ix.const_mul (N+1))
  have ig : Integrable (fderiv ℝ v) (μ.restrict B) := derivative_integrable hv
  have id' := Elastic.Bridge.distance_integrable ig Elastic.Sign.SO_nonempty
  have ic := cost_integrable μ b hv
  have hx : (∫ x in B, N - (N+1)*‖x‖^2 ∂μ) = (∫ x in B, ‖x‖^2 ∂μ) := by
    rw [integral_sub (integrable_const _) (ix.const_mul _),integral_const_mul,
      setIntegral_const,smul_eq_mul,Elastic.Covariance.radial_second]
    field_simp
    ring
  have hp : (∫ x in B, N - (N+1)*‖x‖^2 - ‖v x‖^2 ∂μ) ≤
      ∫ x in B, ((1 - ‖x‖^2) * (∑ i, ‖fderiv ℝ v x (b i)‖^2) -
        2 * ⟪fderiv ℝ v x x, v x⟫) + c * infDist (fderiv ℝ v x) (SO E) ∂μ := by
    apply integral_mono_ae (ia.sub iv) (ic.add (id'.const_mul c))
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx'
    rw [mem_ball,dist_zero_right] at hx'
    simp only [Pi.sub_apply,Pi.add_apply]
    rw [show N - (N+1)*‖x‖^2 = (1 - ‖x‖^2)*N - ‖x‖^2 by ring]
    exact pointwise b (norm_fderiv_le_of_lipschitz ℝ hv) hx'.le (v x)
  rw [integral_sub ia iv,hx,integral_add ic (id'.const_mul c),integral_const_mul] at hp
  rw [add_comm (∫ x in B, ‖v x‖ ^ 2 ∂μ),← sub_le_iff_le_add]
  exact hp.trans (add_le_add h le_rfl)

end Elastic.RadialTest
