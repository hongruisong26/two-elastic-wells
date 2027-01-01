import ElasticLocality
import ElasticEnergy
import ElasticBalls

open MeasureTheory Metric Filter Set Module Elastic.Rank Elastic.Good Elastic.Radial
open scoped NNReal ENNReal
noncomputable section
namespace Elastic.BallEstimate

theorem level_mass {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {U : Set X} (hu : MeasurableSet U) {χ g : X → ℝ} (hi : Integrable χ μ)
    {i : ℝ} (he : ∀ x ∈ U, g x = if χ x = i then 1 else 0) :
    (∫ x in U, g x ∂μ) = μ.real {x ∈ U | χ x = i} := by
  let S := {x ∈ U | χ x = i}
  have hs : NullMeasurableSet S μ :=
    hu.nullMeasurableSet.inter (hi.aemeasurable.nullMeasurable (measurableSet_singleton i))
  have eq : U.indicator g = S.indicator (fun _ => (1:ℝ)) := by
    funext x
    by_cases h : x ∈ U
    · rw [indicator_of_mem h,he _ h]
      by_cases h' : χ x = i
      · rw [ite_eq_left h',indicator_of_mem (show x ∈ S from ⟨h,h'⟩)]
      · rw [ite_eq_right h',indicator_of_notMem (show x ∉ S from fun hx => h' hx.2)]
    · rw [indicator_of_notMem h,indicator_of_notMem (show x ∉ S from fun hx => h hx.1)]
  rw [← integral_indicator hu,eq,integral_indicator₀ hs,setIntegral_const,smul_eq_mul,mul_one]

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]
  {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
  {K : Set (E →L[ℝ] E)}
local notation "B" => ball (0:E) 1
local notation "J" => Elastic.MetricLink.encode b

/-- The small-phase estimate in averages. The two bounds in WeakSingleWell
depend only on the rotation well. -/
theorem unit (hk : SmallPhaseHypothesis K) (hs : WeakSingleWell μ J) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ (f : E → E) (G : E → E →L[ℝ] E),
      IntegrableOn f B μ → IntegrableOn G B μ → Nonempty (StrongApprox μ f G) →
      (⨍ x in B, phase J K (G x) ∂μ) ≤ ε →
      c * (⨍ x in B, phase J K (G x) ∂μ) ≤ (⨍ x in B, error J K (G x) ∂μ) := by
  obtain ⟨ε,c,he,hc,h⟩ := Elastic.Locality.small_phase μ b hk
    (weak_to_single μ J K (Elastic.MetricLink.dominates b) hs)
  have hp : 0 < (μ.real B)⁻¹ := inv_pos.mpr
    (ENNReal.toReal_pos (measure_ball_pos _ _ (by positivity)).ne' measure_ball_lt_top.ne)
  refine ⟨(μ.real B)⁻¹ * ε,c,mul_pos hp he,hc,?_⟩
  intro f G hf hg ha
  simp only [setAverage_eq,smul_eq_mul]
  intro hm
  rw [mul_left_comm]
  exact mul_le_mul_of_nonneg_left (h f G hf hg ha ((mul_le_mul_iff_right₀ hp).mp hm)) hp.le

end Elastic.BallEstimate
end
