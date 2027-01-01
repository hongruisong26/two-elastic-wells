import ElasticGoodExtension
import ElasticTruncate

/-! Combine the mean estimates with the existing weak-type lemma, keeping
the discarded set measurable. All integrals here are unnormalized. -/

open MeasureTheory Metric Module Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Elastic.Good
variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {f : E → V}
  {g d : E → ℝ} {P M : ℝ}

theorem omitted_size [CompleteSpace V] (hf : IntegrableOn f (ball (0 : E) 1) μ)
    (id : IntegrableOn d (ball (0 : E) 1) μ)
    (hd : ∀ᵐ z ∂μ.restrict (ball (0 : E) 1), 0 ≤ d z) :
    μ.real (ball (0 : E) 1 \ retained μ f d) ≤
      4 ^ finrank ℝ E * ∫ z in ball (0 : E) 1, d z ∂μ := by
  have hi := (integrable_indicator_iff measurableSet_ball).mpr id
  have hp : ∀ᵐ z ∂μ, 0 ≤ (ball (0 : E) 1).indicator d z := by
    filter_upwards [ae_imp_of_ae_restrict hd] with z hz
    by_cases hb : z ∈ ball (0 : E) 1
    · rw [indicator_of_mem hb]
      exact hz hb
    · rw [indicator_of_notMem hb]
  rw [← integral_indicator measurableSet_ball]
  exact Elastic.Cost.weak_bad_set hi hp _ 2 (ae_omitted hf d)

theorem Data.truncation [FiniteDimensional ℝ V] (h : Data μ f g d P M)
    (hd : ∀ᵐ z ∂μ.restrict (ball (0 : E) 1), 0 ≤ d z) :
    ∃ (v : E → V) (S : Set E), MeasurableSet S ∧
      LipschitzWith (lipschitzExtensionConstant V * bound (finrank ℝ E) P M) v ∧
      EqOn f v (ball (0 : E) 1 \ S) ∧
      (μ.restrict (ball (0 : E) 1)).real S ≤
        4 ^ finrank ℝ E * ∫ z in ball (0 : E) 1, d z ∂μ := by
  let _ := FiniteDimensional.completeSpace ℝ V
  obtain ⟨v, hv, he, _⟩ := h.extend_vector
  let A := ball (0 : E) 1 \ retained μ f d
  let S := toMeasurable μ A
  have hm : MeasurableSet S := measurableSet_toMeasurable μ A
  refine ⟨v, S, hm, hv, ?_, ?_⟩
  · intro x hx
    apply he
    exact Classical.byContradiction fun hx' => hx.2 (subset_toMeasurable μ A ⟨hx.1, hx'⟩)
  · apply le_trans _ (omitted_size h.hf h.id hd)
    have hA : μ A ≠ ∞ := ne_top_of_le_ne_top measure_ball_lt_top.ne
      (measure_mono (show A ⊆ ball (0 : E) 1 from sdiff_subset))
    rw [measureReal_def, Measure.restrict_apply hm, measureReal_def]
    apply ENNReal.toReal_mono hA
    exact (measure_mono inter_subset_left).trans_eq (measure_toMeasurable A)

variable {W : Type*} [NormedAddCommGroup W]

omit [BorelSpace E] [Nontrivial E] in
/-- For any nonempty compact well set there is a single M, independent of
the map and field. Integrability of the distance and the pointwise estimate
on the field are both consequences, not separate inputs. -/
theorem compact_data {K : Set W} (hc : IsCompact K) (hne : K.Nonempty) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ (f : E → V) (G : E → W) (P : ℝ),
      0 ≤ P → IntegrableOn f (ball (0 : E) 1) μ → IntegrableOn G (ball (0 : E) 1) μ →
      Poincare μ f (fun z => ‖G z‖) P →
      Data μ f (fun z => ‖G z‖) (fun z => infDist (G z) K) P M := by
  obtain ⟨M, hm⟩ := hc.isBounded.subset_closedBall 0
  obtain ⟨a, ha⟩ := hne
  have hnorm (y : W) (hy : y ∈ K) : ‖y‖ ≤ M := by
    simpa only [dist_zero_right] using mem_closedBall.mp (hm hy)
  refine ⟨M, (norm_nonneg a).trans (hnorm a ha), ?_⟩
  intro f G P hp hf hi hP
  refine ⟨hp, (norm_nonneg a).trans (hnorm a ha), hf, hi.norm, ?_, ?_, hP⟩
  · have ic : IntegrableOn (fun _ : E => a) (ball (0 : E) 1) μ :=
      integrableOn_const measure_ball_lt_top.ne
    refine (hi.sub ic).norm.mono' ((continuous_infDist_pt K).comp_aestronglyMeasurable
      hi.aestronglyMeasurable) ?_
    filter_upwards with z
    change ‖infDist (G z) K‖ ≤ ‖G z - a‖
    rw [Real.norm_eq_abs, abs_of_nonneg infDist_nonneg, ← dist_eq_norm]
    exact infDist_le_dist_of_mem ha
  · filter_upwards with z
    obtain ⟨y, hy, he⟩ := hc.exists_infDist_eq_dist ⟨a, ha⟩ (G z)
    rw [he]
    simpa only [dist_zero_right] using
      (dist_triangle (G z) y 0).trans (add_le_add le_rfl
        (show dist y 0 ≤ M by rw [dist_zero_right]; exact hnorm y hy))

end Elastic.Good
