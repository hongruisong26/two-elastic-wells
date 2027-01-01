import ElasticGoodMain
import ElasticDistance

open MeasureTheory Metric Filter Set Elastic.Rank Module
open scoped NNReal ENNReal
noncomputable section
namespace Elastic.Radial
variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]
  (J : (E →L[ℝ] E) →L[ℝ] Z) (K : Set (E →L[ℝ] E))
local notation "B" => ball (0:E) 1

/-- What the single-well displacement estimate must give, for each
Lipschitz bound C. The lower bound T allows a common loss constant. -/
def SingleWell : Prop :=
  ∀ (C : ℝ≥0) (T : ℝ), ∃ M γ : ℝ, T ≤ M ∧ 0 < γ ∧
    ∀ v : E → E, LipschitzWith C v →
      ∃ (y : E → E) (Q : E →L[ℝ] E) (D : ℝ≥0), LipschitzWith D y ∧
        (∀ᵐ x ∂μ.restrict B, fderiv ℝ y x = fderiv ℝ v x) ∧
        Energy μ y Q M ((∫ x in B, phase J K (fderiv ℝ v x) ∂μ) +
          (∫ x in B, error J K (fderiv ℝ v x) ∂μ)) γ

/-- Derivative locality for a Lipschitz replacement agreeing off S. -/
def LocalGradient (f : E → E) (G : E → E →L[ℝ] E) : Prop :=
  ∀ (C : ℝ≥0) (v : E → E) (S : Set E), MeasurableSet S → LipschitzWith C v →
    EqOn f v (B \ S) → ∀ᵐ x ∂μ.restrict B, x ∉ S → fderiv ℝ v x = G x

/-- The small-phase estimate, with all remaining analytic inputs exposed.
The removal set, replacement, labels, finite frames, radial degree and
smallness thresholds are obtained in the proof. -/
def SmallVolume : Prop :=
  ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ (f : E → E) (G : E → E →L[ℝ] E),
    IntegrableOn f B μ → IntegrableOn G B μ →
    Nonempty (Elastic.Good.SmoothApprox μ f (fun x => J (G x))) →
    LocalGradient μ f G → (∫ x in B, phase J K (G x) ∂μ) ≤ ε →
    c * (∫ x in B, phase J K (G x) ∂μ) ≤ (∫ x in B, error J K (G x) ∂μ)

variable {K}
theorem from_single_well (dom : ∀ F, ‖F‖ ≤ ‖J F‖) (hk : SmallPhaseHypothesis K)
    (hs : SingleWell μ J K) : SmallVolume μ J K := by
  let _ : IsFiniteMeasure (μ.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hu : (SO E ∪ K).Nonempty := hk.1.mono subset_union_right
  have hc : IsCompact (SO E ∪ K) := compact_SO.union hk.2.1
  obtain ⟨C,cut⟩ := Elastic.Good.truncation_of_approx μ E
    (hc.image J.continuous) (hu.image J)
  obtain ⟨P,hP⟩ := hc.exists_bound_of_continuousOn (f := id) continuousOn_id
  let L := max P (C:ℝ)
  have hL : 0 ≤ L := le_max_of_le_right (by positivity)
  obtain ⟨M,γ,hm,hg,H⟩ := hs C (4*(1+L))
  obtain ⟨R,hR⟩ := (Elastic.Sign.SO_nonempty : (SO E).Nonempty)
  let U := ‖J‖ * ((C:ℝ) + ‖R‖)
  obtain ⟨ε,c,he,hc',tr⟩ := transferred μ hk hL hm hg
    (show 0 ≤ (4:ℝ) ^ finrank ℝ E by positivity) (show 0 ≤ U by unfold U; positivity)
  refine ⟨ε,c,he,hc',?_⟩
  rintro f G iF iG ⟨ha⟩ loc hsml
  apply tr _ _ (phase_integrable J K iG) (error_integrable J K iG)
    (Eventually.of_forall fun _ => ⟨phase_mem ..,infDist_nonneg⟩) hsml
  intro _
  obtain ⟨v,S,hS,hv,hfv,hsize⟩ := cut f _ iF (J.integrable_comp iG) ha
  have ig : Integrable (fderiv ℝ v) (μ.restrict B) := derivative_integrable hv
  have hb (x : E) : ‖fderiv ℝ v x‖ ≤ C := norm_fderiv_le_of_lipschitz ℝ hv
  refine ⟨S,fun x => phase J K (fderiv ℝ v x),fun x => error J K (fderiv ℝ v x),
    hS,hsize,?_,?_,phase_integrable J K ig,error_integrable J K ig,?_⟩
  · filter_upwards with x
    exact (error_bound J K _ _ hR).trans
      (mul_le_mul_of_nonneg_left (add_le_add_left (hb x) _) (norm_nonneg J))
  · filter_upwards [loc C v S hS hv hfv] with x hx
    intro h
    rw [hx h]
    exact ⟨rfl,rfl⟩
  · obtain ⟨y,Q,D,hy,heq,hyQ⟩ := H v hv
    refine ⟨y,Q,D,hy,?_,hyQ⟩
    filter_upwards [heq] with x hx
    rw [hx]
    exact assigned_image J dom hk (fun A hA => le_max_of_le_left (hP A hA)) _
      (le_max_of_le_right (hb x))

theorem frobenius_small_volume {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (hk : SmallPhaseHypothesis K) (hs : SingleWell μ (Elastic.MetricLink.encode b) K) :
    SmallVolume μ (Elastic.MetricLink.encode b) K :=
  from_single_well μ _ (Elastic.MetricLink.dominates b) hk hs

end Elastic.Radial
end
