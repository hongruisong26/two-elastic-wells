import ElasticDensity
import ElasticAE
import ElasticSobolevLp

/-! Gradient approximation by smooth maps without enlarging the gradient bound on the ball. -/
noncomputable section
namespace Elastic.Piola
open MeasureTheory Metric Filter Set Elastic.Density ContinuousLinearMap
open scoped ContDiff NNReal Topology Convolution
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {v : E → E} {L : ℝ≥0}
local notation "B" => ball (0:E) 1

theorem kernel_bound {s : ℝ} (k : Density.Kernel E s)
    {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y] {h : E → Y}
    (hh : ∀ y, ‖h y‖ ≤ L) (x : E) : ‖k.op h x‖ ≤ L := by
  rw [Density.Kernel.op, convolution_lsmul]
  refine (norm_integral_le_integral_norm _).trans ?_
  calc
    _ ≤ ∫ u, k.φ u * (L:ℝ) := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        (k.integ.mul_const _)
      filter_upwards with u
      rw [norm_smul, Real.norm_of_nonneg (k.pos u)]
      exact mul_le_mul_of_nonneg_left (hh _) (k.pos u)
    _ = _ := by rw [integral_mul_const, k.mass, one_mul]

theorem smooth_approx (hv : LipschitzWith L v) :
    ∃ u : ℕ → E → E, (∀ j, ContDiff ℝ ∞ (u j)) ∧
      (∀ j x, x ∈ B → ‖fderiv ℝ (u j) x‖ ≤ L) ∧
      Tendsto (fun j => ∫ x in B, ‖fderiv ℝ v x - fderiv ℝ (u j) x‖) atTop (𝓝 0) := by
  obtain ⟨iv, ig, hw⟩ := Sobolev.sobolev_of_lipschitz hv hv.ae_differentiableAt
    (isBounded_ball (x := (0:E)) (r := 1)) 1
  have : IsFiniteMeasure (volume.restrict (B)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have iv' : IntegrableOn v B := iv.integrable le_rfl
  have ig' : IntegrableOn (fderiv ℝ v) B := ig.integrable le_rfl
  let u := mollify (0:E) zero_lt_one v
  have hd (j : ℕ) (x : E) (hx : x ∈ B) : fderiv ℝ (u j) x =
      ratio j • mollify 0 zero_lt_one (fderiv ℝ v) j x :=
    (mollify_deriv zero_lt_one iv' ig' hw j x hx).fderiv
  refine ⟨u, ?_, ?_, ?_⟩
  · intro j
    let k := Density.Kernel.choose E (radius_pos zero_lt_one j)
    have hc : ContDiff ℝ ∞ (k.op ((B).indicator v)) :=
      k.compact.contDiff_convolution_left (lsmul ℝ ℝ) k.smooth
        (iv'.integrable_indicator measurableSet_ball).locallyIntegrable
    exact hc.comp (show ContDiff ℝ ∞ (shrink (0:E) (ratio j)) by unfold shrink; fun_prop)
  · intro j x hx
    have hb (y : E) : ‖(B).indicator (fderiv ℝ v) y‖ ≤ L := by
      by_cases hy : y ∈ B
      · rw [indicator_of_mem hy]
        exact norm_fderiv_le_of_lipschitz ℝ hv
      · rw [indicator_of_notMem hy, norm_zero]
        exact L.coe_nonneg
    rw [hd j x hx, norm_smul, Real.norm_of_nonneg (ratio_pos j).le]
    exact (mul_le_of_le_one_left (norm_nonneg _) (ratio_lt j).le).trans (kernel_bound _ hb _)
  · apply (mollify_scaled_limit zero_lt_one ig').congr'
    filter_upwards with j
    apply setIntegral_congr_fun measurableSet_ball
    intro x hx
    dsimp only
    rw [hd j x hx]

end Elastic.Piola
