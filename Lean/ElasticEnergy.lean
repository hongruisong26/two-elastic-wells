import ElasticEnergyBase

open MeasureTheory Metric Filter Set Elastic.Rank Module
open scoped RealInnerProductSpace NNReal ENNReal
noncomputable section
namespace Elastic.Radial

variable {E Z : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedAddCommGroup Z] [NormedSpace ℝ Z]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]
  (J : (E →L[ℝ] E) →L[ℝ] Z)
local notation "B" => ball (0:E) 1

/-- Convert the two single-well estimates to the entire projected energy
    interface. The same constants serve every test direction and every v
    with the chosen Lipschitz bound. No compactness of K is used here. -/
theorem weak_to_single (K : Set (E →L[ℝ] E)) (dom : ∀ G, ‖G‖ ≤ ‖J G‖)
    (hs : WeakSingleWell μ J) : SingleWell μ J K := by
  intro C T
  obtain ⟨P,γ,hP,hγ,H⟩ := hs C
  let A := ‖J‖ * ((C:ℝ)+1) + 1
  let M := max T (max (P * A ^ (1+2*γ)) ((4*P + ((C:ℝ)+1)) * A))
  have hA : 0 ≤ A := by unfold A; positivity
  have hm₁ : P * A ^ (1+2*γ) ≤ M := (le_max_left _ _).trans (le_max_right _ _)
  have hm₂ : (4*P + ((C:ℝ)+1)) * A ≤ M := (le_max_right _ _).trans (le_max_right _ _)
  refine ⟨M,γ,le_max_left _ _,hγ,?_⟩
  intro v hv
  obtain ⟨y,Q,D,hy,heq,hQ,hd,hg⟩ := H v hv
  let s := (∫ x in B, phase J K (fderiv ℝ v x) ∂μ) + ∫ x in B, error J K (fderiv ℝ v x) ∂μ
  let r := ∫ x in B, rotError J (fderiv ℝ v x) ∂μ
  have hs₀ : 0 ≤ s := add_nonneg (integral_nonneg fun x => (phase_mem J K _).1)
    (integral_nonneg fun _ => infDist_nonneg)
  have hr₀ : 0 ≤ r := integral_nonneg fun _ => infDist_nonneg
  have hr : r ≤ A * s := rotation_integral_bound μ J K hv
  have hlin : (4 * P + ((C:ℝ)+1)) * r ≤ M * s := by
    calc
      _ ≤ (4 * P + ((C:ℝ)+1)) * (A * s) := mul_le_mul_of_nonneg_left hr (by positivity)
      _ = _ * A * s := (mul_assoc _ _ _).symm
      _ ≤ _ := mul_le_mul_of_nonneg_right hm₂ hs₀
  change (∫ x in B, ‖Q - fderiv ℝ y x‖ ^ 2 ∂μ) ≤ P * r at hg
  refine ⟨y,Q,D,hy,heq,hQ,energy_disp_integrable μ hy Q,energy_grad_integrable μ hy Q,?_,?_,?_⟩
  · refine hd.trans ?_
    calc
      P * r ^ (1 + 2*γ) ≤ P * (A * s) ^ (1 + 2*γ) :=
        mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hr₀ hr (by positivity)) hP.le
      _ = P * A ^ (1 + 2*γ) * s ^ (1 + 2*γ) := by
        rw [Real.mul_rpow hA hs₀, mul_assoc]
      _ ≤ M * s ^ (1 + 2*γ) := mul_le_mul_of_nonneg_right hm₁ (by positivity)
  · change 4 * (∫ x in B, ‖Q - fderiv ℝ y x‖ ^ 2 ∂μ) ≤ M * s
    linarith only [hg,hlin,mul_nonneg (show 0 ≤ (C:ℝ)+1 by positivity) hr₀]
  · intro e he
    obtain ⟨hi,hh⟩ := integrated_diagonal μ J dom hv hy heq hQ e he
    refine ⟨hi,?_⟩
    change 2 * (∫ x in B, diagErr Q y e x ∂μ) ≤
      (∫ x in B, ‖Q - fderiv ℝ y x‖ ^ 2 ∂μ) + ((C:ℝ)+1) * r at hh
    change (∫ x in B, diagErr Q y e x ∂μ) ≤ M * s / 2
    linarith only [hh,hg,hlin,mul_nonneg hP.le hr₀]

variable [Nontrivial E] {K : Set (E →L[ℝ] E)}

/-- The small-volume implication now needs only the two original quadratic
    estimates for one rotation. -/
theorem from_weak_single_well (dom : ∀ G, ‖G‖ ≤ ‖J G‖)
    (hk : SmallPhaseHypothesis K) (hs : WeakSingleWell μ J) :
    SmallVolume μ J K :=
  from_single_well μ J dom hk (weak_to_single μ J K dom hs)

/-- Specialization to the matrix Frobenius metric. -/
theorem frobenius_weak_small_volume {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (hk : SmallPhaseHypothesis K) (hs : WeakSingleWell μ (Elastic.MetricLink.encode b)) :
    SmallVolume μ (Elastic.MetricLink.encode b) K :=
  from_weak_single_well μ _ (Elastic.MetricLink.dominates b) hk hs

end Elastic.Radial
