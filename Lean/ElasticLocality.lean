import ElasticIdentify
import ElasticResidual
import ElasticCoincide

open MeasureTheory Metric Filter Set Module Elastic.Rank Elastic.Good Elastic.Radial
open scoped NNReal ENNReal
noncomputable section
namespace Elastic.Locality
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]
  {f : E → E} {G : E → E →L[ℝ] E}
local notation "B" => ball (0:E) 1

/-- Identify the original gradient on any measurable agreement set.
Apply the truncation to each small residual, not to the given replacement. -/
theorem local_gradient (a : StrongApprox μ f G) (hf : IntegrableOn f B μ)
    (hg : IntegrableOn G B μ) : LocalGradient μ f G := by
  let _ : IsFiniteMeasure (μ.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  intro C v S hs hv he
  obtain ⟨L,cut⟩ := a.residual hf hg
  have hd (j : ℕ) : IntegrableOn (a.D j) B μ :=
    ((a.cD j).continuousOn.integrableOn_compact
      (isCompact_closedBall (0:E) 1)).mono_set ball_subset_closedBall
  have ht : MeasurableSet (B \ S) := measurableSet_ball.diff hs
  suffices ∀ᵐ x ∂μ.restrict B, x ∈ B \ S → fderiv ℝ v x = G x by
    filter_upwards [this,ae_restrict_mem measurableSet_ball] with x hx hx' h
    exact hx ⟨hx',h⟩
  apply identify (L := L) ht (derivative_integrable hv) hg hd a.tD
  intro δ hδ
  refine ⟨4 ^ finrank ℝ E * (δ:ℝ)⁻¹,?_⟩
  intro j
  obtain ⟨w,U,hu,hw,hew,hsize⟩ := cut δ hδ j
  refine ⟨U,hu,by rw [mul_assoc]; exact hsize,?_⟩
  have hsame : EqOn (v - a.k j) w ((B \ S) \ U) := by
    intro x hx
    change v x - a.k j x = w x
    rw [← he hx.1]
    exact hew ⟨hx.1.1,hx.2⟩
  have hder := coincide μ (ht.diff hu) hsame
  have dv : ∀ᵐ x ∂μ, DifferentiableAt ℝ v x := hv.ae_differentiableAt
  have dw : ∀ᵐ x ∂μ, DifferentiableAt ℝ w x := hw.ae_differentiableAt
  apply ae_restrict_of_ae
  filter_upwards [hder,dv,dw] with x hx hvx hwx hT hU
  rw [hx ⟨hT,hU⟩ _ _ (hvx.hasFDerivAt.sub (a.hd j x hT.1)) hwx.hasFDerivAt]
  exact norm_fderiv_le_of_lipschitz ℝ hw

/-- Lemma 4 for the strong approximation definition on the unit ball.
One uniform pair of constants works for all maps. -/
theorem small_phase (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {K : Set (E →L[ℝ] E)} (hk : SmallPhaseHypothesis K)
    (hs : SingleWell μ (Elastic.MetricLink.encode b) K) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ (f : E → E) (G : E → E →L[ℝ] E),
      IntegrableOn f B μ → IntegrableOn G B μ → Nonempty (StrongApprox μ f G) →
      (∫ x in B, phase (Elastic.MetricLink.encode b) K (G x) ∂μ) ≤ ε →
      c * (∫ x in B, phase (Elastic.MetricLink.encode b) K (G x) ∂μ) ≤
        (∫ x in B, error (Elastic.MetricLink.encode b) K (G x) ∂μ) := by
  obtain ⟨ε,c,he,hc,h⟩ := frobenius_small_volume μ b hk hs
  refine ⟨ε,c,he,hc,?_⟩
  rintro f G hf hg ⟨a⟩
  exact h f G hf hg ⟨a.image _ (Elastic.MetricLink.dominates b) hg⟩ (local_gradient a hf hg)

end Elastic.Locality
end
