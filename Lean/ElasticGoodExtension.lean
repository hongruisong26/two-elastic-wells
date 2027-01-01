import ElasticGoodDyadic
import Mathlib.MeasureTheory.Covering.DensityTheorem
import Mathlib.Analysis.Calculus.FDeriv.Basic

/-! Lebesgue differentiation on the clipped balls and Lipschitz extension. -/
open MeasureTheory Metric Module Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Elastic.Good

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]
  [NormedAddCommGroup V] [NormedSpace ℝ V] {f : E → V}

/-- The Lebesgue-point hypothesis costs only a null set. We apply differentiation
to the zero extension and compare the two ball conventions on the interior. -/
theorem ae_mean_limit [CompleteSpace V] (hf : IntegrableOn f (ball (0 : E) 1) μ) :
    ∀ᵐ x ∂μ, x ∈ ball (0 : E) 1 → meanLimit μ f x := by
  let F := (ball (0 : E) 1).indicator f
  have hi : Integrable F μ := (integrable_indicator_iff measurableSet_ball).mpr hf
  have ht : ∀ᵐ x ∂μ, Tendsto (fun r : ℝ => ⨍ z in closedBall x r, F z ∂μ)
      (𝓝[>] 0) (𝓝 (F x)) := by
    filter_upwards [IsUnifLocDoublingMeasure.ae_tendsto_average μ hi.locallyIntegrable 0]
      with x hx
    exact hx (fun _ : ℝ => x) id tendsto_id (by simp)
  filter_upwards [ht] with x hx hxB
  have he : F x = f x := indicator_of_mem hxB f
  rw [he] at hx
  apply hx.congr'
  obtain ⟨ρ, hρ, hsubset⟩ := Metric.mem_nhds_iff.mp (isOpen_ball.mem_nhds hxB)
  filter_upwards [self_mem_nhdsWithin,
    (eventually_lt_nhds hρ).filter_mono nhdsWithin_le_nhds] with r hr hlt
  have hp : 0 ≤ r := le_of_lt hr
  have hsub : ball x r ⊆ ball (0 : E) 1 := (ball_subset_ball hlt.le).trans hsubset
  have hae : ball x r =ᵐ[μ] closedBall x r :=
    ae_eq_of_subset_of_measure_ge ball_subset_closedBall
      (by rw [Measure.addHaar_closedBall μ x hp, Measure.addHaar_ball μ x hp])
      measurableSet_ball.nullMeasurableSet measure_closedBall_lt_top.ne
  rw [← setAverage_congr hae, mean, clip, inter_eq_left.mpr hsub]
  apply average_congr
  filter_upwards [ae_restrict_mem measurableSet_ball] with z hz
  exact indicator_of_mem (hsub hz) f

/-- Exactly the exceptional-set premise of the centered weak-type estimate,
with the zero extension and a radius cap of two. -/
theorem ae_omitted [CompleteSpace V] (hf : IntegrableOn f (ball (0 : E) 1) μ)
    (d : E → ℝ) :
    ∀ᵐ x ∂μ, x ∈ ball (0 : E) 1 \ retained μ f d → ∃ r : ℝ, 0 < r ∧ r ≤ 2 ∧
      1 < (⨍ z in ball x r, (ball (0 : E) 1).indicator d z ∂μ) := by
  filter_upwards [ae_mean_limit hf] with x hx hb
  by_contra! h
  exact hb.2 ⟨hb.1, h, hx hb.1⟩

/-- Data for the truncation. In the intended application g=|Df|,
d is distance to the wells and M bounds the norms of their elements. -/
structure Data (μ : Measure E) (f : E → V) (g d : E → ℝ) (P M : ℝ) : Prop where
  hp : 0 ≤ P
  hm : 0 ≤ M
  hf : IntegrableOn f (ball (0 : E) 1) μ
  ig : IntegrableOn g (ball (0 : E) 1) μ
  id : IntegrableOn d (ball (0 : E) 1) μ
  hgd : ∀ᵐ z ∂μ.restrict (ball (0 : E) 1), g z ≤ d z + M
  poincare : Poincare μ f g P

def bound (n : ℕ) (P M : ℝ) : ℝ≥0 :=
  (8 * (4 ^ n * (P * (2 ^ n + M)))).toNNReal

variable {g d : E → ℝ} {P M : ℝ}

theorem Data.lipschitz [CompleteSpace V] (h : Data μ f g d P M) :
    LipschitzOnWith (bound (finrank ℝ E) P M) f (retained μ f d) := by
  have hp := h.hp
  have hm := h.hm
  have hx {x : E} (hx : x ∈ retained μ f d) :=
    h.poincare.oscillation_at h.hp h.ig h.id h.hgd hx
  apply LipschitzOnWith.of_dist_le_mul
  intro x h₁ y h₂
  rw [bound, Real.coe_toNNReal _ (by positivity)]
  exact two_points h.hf h₁.1 h₂.1 h₁.2.2 h₂.2.2 (by positivity) (hx h₁) (hx h₂)

/-- The scalar extension has no loss in the Lipschitz constant. -/
theorem Data.extend_real {u : E → ℝ} (h : Data μ u g d P M) :
    ∃ v : E → ℝ, LipschitzWith (bound (finrank ℝ E) P M) v ∧
      EqOn u v (retained μ u d) :=
  h.lipschitz.extend_real

/-- The vector extension has a factor depending only on the target.
The bound is on the operator norm of the Fréchet derivative when it exists. -/
theorem Data.extend_vector [FiniteDimensional ℝ V] (h : Data μ f g d P M) :
    ∃ v : E → V,
      LipschitzWith (lipschitzExtensionConstant V * bound (finrank ℝ E) P M) v ∧
      EqOn f v (retained μ f d) ∧
      ∀ x : E, ∀ L : E →L[ℝ] V, HasFDerivAt v L x →
        ‖L‖ ≤ ((lipschitzExtensionConstant V * bound (finrank ℝ E) P M : ℝ≥0) : ℝ) := by
  let _ := FiniteDimensional.completeSpace ℝ V
  obtain ⟨v, hv, he⟩ := h.lipschitz.extend_finite_dimension
  exact ⟨v, hv, he, fun _ _ hl => hl.le_of_lipschitz hv⟩

end Elastic.Good
