import ElasticPiolaSmooth
import ElasticPiolaApprox
import ElasticDirectCof

/-! The weak Piola identity for global Lipschitz maps and tests.
The cofactor pairing is Lipschitz on the common bounded gradient range. -/
noncomputable section
namespace Elastic.Piola
open MeasureTheory Metric Filter
open scoped RealInnerProductSpace NNReal Topology
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  (b : OrthonormalBasis ι ℝ E)
local notation "Op" => E →L[ℝ] E

def testPair (p : Op × Op) : ℝ := ∑ i, ⟪cof b p.1 (b i), p.2 (b i)⟫

theorem testPair_C1 : ContDiff ℝ 1 (testPair b) := by
  apply ContDiff.sum
  intro i _
  exact (((Elastic.Direct.smooth_cof b).comp contDiff_fst).clm_apply contDiff_const).inner ℝ
    (contDiff_snd.clm_apply contDiff_const)

variable [MeasurableSpace E] [BorelSpace E] {L K : ℝ≥0} {v g : E → E}
local notation "B" => ball (0:E) 1

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem grad_pair_mem (hg : LipschitzWith K g)
    (hv : ∀ x ∈ B, ‖fderiv ℝ v x‖ ≤ L) {x : E} (hx : x ∈ B) :
    (fderiv ℝ v x, fderiv ℝ g x) ∈ closedBall (0 : Op × Op) (max (L:ℝ) K) := by
  rw [mem_closedBall, dist_zero_right, Prod.norm_def]
  exact max_le_max (hv x hx) (norm_fderiv_le_of_lipschitz ℝ hg)

theorem integrable_testPair (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (hg : LipschitzWith K g) (hv : ∀ x ∈ B, ‖fderiv ℝ v x‖ ≤ L) :
    IntegrableOn (fun x => testPair b (fderiv ℝ v x, fderiv ℝ g x)) B μ := by
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0 : Op × Op) (max (L:ℝ) K)).exists_bound_of_continuousOn
    (testPair_C1 b).continuous.continuousOn
  have h : IntegrableOn (fun _ : E => C) B μ := integrableOn_const measure_ball_lt_top.ne
  apply h.mono'
  · exact ((testPair_C1 b).continuous.measurable.comp
      ((measurable_fderiv ℝ v).prodMk (measurable_fderiv ℝ g))).aestronglyMeasurable
  · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact hC _ (grad_pair_mem hg hv hx)

theorem piola_volume (hv : LipschitzWith L v) (hg : LipschitzWith K g)
    (h0 : ∀ x, x ∉ B → g x = 0) :
    (∫ x in B, ∑ i, ⟪cof b (fderiv ℝ v x) (b i), fderiv ℝ g x (b i)⟫) = 0 := by
  obtain ⟨u,hu,hb,ht⟩ := smooth_approx hv
  obtain ⟨D,hD⟩ := (testPair_C1 b).contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0 : Op × Op) (max (L:ℝ) K)) (isCompact_closedBall ..)
  have hF (x : E) (_ : x ∈ B) : ‖fderiv ℝ v x‖ ≤ L := norm_fderiv_le_of_lipschitz ℝ hv
  have hv' := integrable_testPair b volume hg hF
  have : IsFiniteMeasure (volume.restrict (B)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have ht' := ht.const_mul (D:ℝ)
  rw [mul_zero] at ht'
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto ht'
  filter_upwards with j
  have hu' := integrable_testPair b volume hg (hb j)
  have hI : IntegrableOn (fun x => ‖fderiv ℝ v x - fderiv ℝ (u j) x‖) B := by
    have hJ : IntegrableOn (fderiv ℝ (u j)) B :=
      ((hu j).continuous_fderiv (by simp) |>.continuousOn.integrableOn_compact
        (isCompact_closedBall (0:E) 1)).mono_set ball_subset_closedBall
    exact ((Elastic.Radial.derivative_integrable hv).sub hJ).norm
  have he : (∫ x in B, testPair b (fderiv ℝ (u j) x, fderiv ℝ g x)) = 0 :=
    piola_smooth b (hu j) hg h0
  change ‖∫ x in B, testPair b (fderiv ℝ v x, fderiv ℝ g x)‖ ≤ _
  rw [← sub_zero (∫ x in B, testPair b (fderiv ℝ v x, fderiv ℝ g x)), ← he,
    ← integral_sub hv' hu', ← integral_const_mul]
  apply norm_integral_le_of_norm_le (hI.const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  have h := hD.dist_le_mul _ (grad_pair_mem hg hF hx) _ (grad_pair_mem hg (hb j) hx)
  rw [Prod.dist_eq, dist_self, max_eq_left dist_nonneg, dist_eq_norm, dist_eq_norm] at h
  exact h

/-- The weak Piola identity with no smoothness assumptions beyond Lipschitz continuity.
It holds for any normalization of additive Haar measure. -/
theorem piola (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (hv : LipschitzWith L v) (hg : LipschitzWith K g) (h0 : ∀ x, x ∉ B → g x = 0) :
    (∫ x in B, ∑ i, ⟪cof b (fderiv ℝ v x) (b i), fderiv ℝ g x (b i)⟫ ∂μ) = 0 := by
  rw [Measure.isAddLeftInvariant_eq_smul μ volume, Measure.restrict_smul,
    integral_smul_nnreal_measure, piola_volume b hv hg h0, smul_zero]

end Elastic.Piola
