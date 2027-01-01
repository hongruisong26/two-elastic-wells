import ElasticGeometric
import ElasticKornPoincare

open MeasureTheory Metric Filter Set Module Elastic.Rank Elastic.Radial
open scoped RealInnerProductSpace Topology ENNReal NNReal
noncomputable section
namespace Elastic.Single
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]
local notation "B" => ball (0:E) 1
local notation "Iop" => ContinuousLinearMap.id ℝ (E →L[ℝ] E)

def Gain : Prop :=
  ∀ C : ℝ≥0, ∃ H γ : ℝ, 0 < H ∧ 0 < γ ∧
    ∀ (v:E → E), LipschitzWith C v → (∫ x in B, v x ∂μ) = 0 →
    ∀ Q ∈ SO E, (∀ R ∈ SO E,
      (∫ x in B, ‖Q x-v x‖^2 ∂μ) ≤ (∫ x in B, ‖R x-v x‖^2 ∂μ)) →
    (∫ x in B, ‖Q x-v x‖^2 ∂μ) ≤ H * ((∫ x in B, ‖Q - fderiv ℝ v x‖^2 ∂μ)
      + ((C:ℝ)+1) * (∫ x in B, infDist (fderiv ℝ v x) (SO E) ∂μ)) ^ (1+2*γ)

/-- The rotation minimizing displacement controls the gradient, even
though geometric rigidity may have selected a different rotation. -/
theorem best_gradient (he : RotationEnergy μ) (C : ℝ≥0) :
    ∃ L : ℝ, 0 < L ∧ ∀ (v:E → E), LipschitzWith C v → (∫ x in B, v x ∂μ) = 0 →
      ∀ Q : E →L[ℝ] E, (∀ R ∈ SO E,
        (∫ x in B, ‖Q x - v x‖^2 ∂μ) ≤ (∫ x in B, ‖R x - v x‖^2 ∂μ)) →
        (∫ x in B, ‖Q - fderiv ℝ v x‖^2 ∂μ) ≤
          L * (∫ x in B, infDist (fderiv ℝ v x) (SO E) ∂μ) := by
  obtain ⟨P,hP,H⟩ := he C
  obtain ⟨T,hT,A⟩ := transfer μ (show 0 < (4:ℝ) * 2 ^ finrank ℝ E by positivity)
  refine ⟨T*P, mul_pos hT hP,?_⟩
  intro v hv hz Q best
  obtain ⟨R,hR,hg⟩ := H v hv
  rw [mul_assoc]
  exact (A C v hv Q R (best R hR) (Elastic.Korn.poincare hv hz R)).trans
    (mul_le_mul_of_nonneg_left hg hT.le)

theorem assemble (he : RotationEnergy μ) (gain : Gain μ) : WeakSingleWell μ Iop := by
  intro C
  obtain ⟨L,hL,best⟩ := best_gradient μ he C
  obtain ⟨H,γ,hH,hγ,improve⟩ := gain C
  let A := L + ((C:ℝ)+1)
  let M := max L (H * A ^ (1+2*γ))
  have hm : 0 < M := hL.trans_le (le_max_left ..)
  refine ⟨M,γ,hm,hγ,?_⟩
  intro v hv
  obtain ⟨d,hy,hz⟩ := translate μ hv
  let y := fun x => v x - d
  obtain ⟨Q,hQ,hmin⟩ := Elastic.Variation.exists_minimum μ hy.continuous
  have hder (x) : fderiv ℝ y x = fderiv ℝ v x := by unfold y; rw [fderiv_sub_const]
  have hgrad := best y hy hz Q hmin
  have hdisp := improve y hy hz Q hQ hmin
  let t := ∫ x in B, infDist (fderiv ℝ v x) (SO E) ∂μ
  have hp : 0 ≤ t := integral_nonneg fun _ => infDist_nonneg
  have hx : (∫ x in B, infDist (fderiv ℝ y x) (SO E) ∂μ) = t := by simp only [hder,t]
  rw [hx] at hgrad hdisp
  refine ⟨y,Q,C,hy,Eventually.of_forall hder,hQ,?_,?_⟩
  · simp only [Elastic.Rigid.rotError_id]
    apply hdisp.trans
    have h1 : (∫ x in B, ‖Q - fderiv ℝ y x‖^2 ∂μ) + ((C:ℝ)+1)*t ≤ A*t := by
      rw [show A = L + ((C:ℝ)+1) by rfl,add_mul L]
      exact add_le_add hgrad le_rfl
    have h2 := Real.rpow_le_rpow
      (add_nonneg (integral_nonneg fun _ => sq_nonneg _) (mul_nonneg (by positivity) hp))
      h1 (show 0 ≤ 1 + 2*γ by positivity)
    apply (mul_le_mul_of_nonneg_left h2 hH.le).trans
    rw [Real.mul_rpow (by unfold A; positivity) hp,← mul_assoc]
    exact mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg hp _)
  · simp only [Elastic.Rigid.rotError_id]
    exact hgrad.trans (mul_le_mul_of_nonneg_right (le_max_left ..) hp)

end Elastic.Single
end
