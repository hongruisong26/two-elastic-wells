import ElasticAverage
import ElasticApproxOn

open MeasureTheory Metric Filter Set Elastic.Rank Elastic.Good Elastic.Radial
open scoped NNReal ENNReal
noncomputable section
namespace Elastic.BallEstimate
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]
  {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
  {K : Set (E →L[ℝ] E)}
local notation "J" => Elastic.MetricLink.encode b

def OnSubballs (K : Set (E →L[ℝ] E)) : Prop :=
  ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ (a : E) (R : ℝ) (f : E → E) (G : E → E →L[ℝ] E),
    IntegrableOn f (ball a R) μ → IntegrableOn G (ball a R) μ →
    Nonempty (ApproxOn μ (ball a R) f G) →
    ∀ z : E, ∀ r : ℝ, 0 < r → ball z r ⊆ ball a R →
      (⨍ x in ball z r, phase J K (G x) ∂μ) ≤ ε →
      c * (⨍ x in ball z r, phase J K (G x) ∂μ) ≤ (⨍ x in ball z r, error J K (G x) ∂μ)

def TailEstimate (K : Set (E →L[ℝ] E)) : Prop :=
  ∃ T C : ℝ, 0 < T ∧ 0 < C ∧ ∀ (a : E) (R : ℝ), 0 < R →
    ∀ (f : E → E) (G : E → E →L[ℝ] E),
      IntegrableOn f (ball a R) μ → IntegrableOn G (ball a R) μ →
      Nonempty (ApproxOn μ (ball a R) f G) →
      min (∫ x in ball a R, phase J K (G x) ∂μ)
          (∫ x in ball a R, 1 - phase J K (G x) ∂μ) ≤
        C * (∫ x in ball a R, max (error J K (G x) - T) 0 ∂μ)

theorem tail_of_subballs (h : OnSubballs μ b K) : TailEstimate μ b K := by
  obtain ⟨ε,c,he,hc,app⟩ := h
  obtain ⟨T,C,ht,hC,tail⟩ := Elastic.Balls.tail μ hc he
  refine ⟨T,C,ht,hC,?_⟩
  intro a R hr f G hf hg ha
  let U := ball a R
  have hu : MeasurableSet U := measurableSet_ball
  let _ : IsFiniteMeasure (μ.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  let χ := U.indicator (fun x => phase J K (G x))
  have hi : Integrable χ μ := (integrable_indicator_iff hu).mpr (phase_integrable J K hg)
  have e1 : (∫ x in U, phase J K (G x) ∂μ) = μ.real {x ∈ U | χ x = 1} := by
    apply level_mass hu hi
    intro x hx
    rw [show χ x = phase J K (G x) from indicator_of_mem hx _]
    unfold phase
    split <;> simp
  have e0 : (∫ x in U, 1 - phase J K (G x) ∂μ) = μ.real {x ∈ U | χ x = 0} := by
    apply level_mass hu hi
    intro x hx
    rw [show χ x = phase J K (G x) from indicator_of_mem hx _]
    unfold phase
    split <;> simp
  rw [e1,e0,min_comm]
  apply tail a R χ _ hr hi (error_integrable J K hg)
  intro z r hr' sub
  have heq : (⨍ x in ball z r, χ x ∂μ) = ⨍ x in ball z r, phase J K (G x) ∂μ := by
    apply setAverage_congr_fun measurableSet_ball
    exact Eventually.of_forall fun _ hx => indicator_of_mem (sub hx) _
  rw [heq]
  exact app a R f G hf hg ha z r hr' sub

end Elastic.BallEstimate
end
