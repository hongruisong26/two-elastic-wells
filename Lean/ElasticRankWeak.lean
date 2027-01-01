import ElasticRankAverage
import ElasticRankDensity
import ElasticRankMatrix

/-! Tests against every integrable density on the unit interval.
ElasticRankDensity is the unmodified mathlib ContinuousMapDense module built locally. -/
noncomputable section
namespace Elastic.Rank
open MeasureTheory Set Filter
open scoped Topology
variable {θ : ℝ}

def unitMeasure : Measure ℝ := volume.restrict (Ioc 0 1)

theorem pulse_mul_integrable (h0 : 0 < θ) (h1 : θ < 1) (j : ℕ)
    {g : ℝ → ℝ} (hg : Integrable g unitMeasure) :
    Integrable (fun x => pulse θ (j*x) * g x) unitMeasure := by
  apply hg.mono
  · have hm : Measurable (fun x : ℝ => pulse θ (j*x)) :=
      (pulse_measurable θ).comp (measurable_const.mul measurable_id)
    exact hm.aestronglyMeasurable.mul hg.aestronglyMeasurable
  · apply Eventually.of_forall
    intro x
    rw [norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (pulse_bound h0 h1 _)

theorem pulse_weak_star (h0 : 0 < θ) (h1 : θ < 1) {g : ℝ → ℝ}
    (hg : Integrable g unitMeasure) :
    Tendsto (fun j : ℕ => ∫ x, pulse θ (j*x) * g x ∂unitMeasure) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  have hu : Integrable g (volume.restrict (Ioc 0 1)) := hg
  obtain ⟨f,_,hclose,hf,hfi⟩ :=
    hu.exists_hasCompactSupport_integral_sub_le (show 0 < ε/2 by linarith)
  have ht := pulse_continuous_test h0 h1 f hf
  simp only [intervalIntegral.integral_of_le (show (0:ℝ) ≤ 1 from zero_le_one)] at ht
  filter_upwards [Metric.tendsto_nhds.mp ht (ε/2) (by linarith)] with j hj
  rw [dist_zero_right] at hj ⊢
  let X := fun x : ℝ => pulse θ (j*x) * g x
  let Y := fun x : ℝ => pulse θ (j*x) * f x
  have he : ‖(∫ x, X x ∂unitMeasure) - ∫ x, Y x ∂unitMeasure‖ ≤ ε/2 := by
    rw [← integral_sub (pulse_mul_integrable h0 h1 j hg)
        (pulse_mul_integrable h0 h1 j hfi)]
    refine (norm_integral_le_of_norm_le (hu.sub hfi).norm ?_).trans hclose
    apply Eventually.of_forall
    intro x
    change ‖pulse θ (j*x) * g x - pulse θ (j*x) * f x‖ ≤ ‖g x - f x‖
    rw [← mul_sub,norm_mul]
    exact mul_le_of_le_one_left (norm_nonneg _) (pulse_bound h0 h1 _)
  change ‖∫ x, X x ∂unitMeasure‖ < ε
  change ‖∫ x, Y x ∂unitMeasure‖ < ε/2 at hj
  have he' := norm_sub_norm_le (∫ x, X x ∂unitMeasure) (∫ x, Y x ∂unitMeasure)
  linarith

theorem alternating_test {Z : Type*} (F G : Z) (φ : Z → ℝ)
    (h0 : 0 < θ) (h1 : θ < 1) {g : ℝ → ℝ} (hg : Integrable g unitMeasure) :
    Tendsto (fun j : ℕ => ∫ x, φ (if Int.fract ((j:ℝ)*x) < θ then F else G) * g x
      ∂unitMeasure) atTop
      (𝓝 ((θ * φ F + (1-θ) * φ G) * ∫ x, g x ∂unitMeasure)) := by
  let c := θ * φ F + (1-θ) * φ G
  let d := φ F - φ G
  have ht := ((pulse_weak_star h0 h1 hg).const_mul d).const_add
    (c * ∫ x, g x ∂unitMeasure)
  rw [mul_zero, add_zero] at ht
  apply ht.congr'
  apply Eventually.of_forall
  intro j
  dsimp only
  rw [← integral_const_mul, ← integral_const_mul,
      ← integral_add (hg.const_mul c) ((pulse_mul_integrable h0 h1 j hg).const_mul d)]
  apply integral_congr_ae
  apply Eventually.of_forall
  intro x
  dsimp only [pulse,c,d]
  split <;> ring

end Elastic.Rank
