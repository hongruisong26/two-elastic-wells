import ElasticEnergy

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

/-- The quadratic estimate can also be supplied in the metric of J. This
    is useful when J consists of orthonormal columns and its norm is Frobenius. -/
theorem gradient_encoded_integrable {D : ℝ≥0} {y : E → E} (hy : LipschitzWith D y)
    (Q : E →L[ℝ] E) :
    IntegrableOn (fun x => ‖J (Q - fderiv ℝ y x)‖ ^ 2) B μ := by
  have hi := energy_grad_integrable μ hy Q
  have hm : AEStronglyMeasurable (fun x => ‖J (Q - fderiv ℝ y x)‖ ^ 2) (μ.restrict B) :=
    (J.continuous.comp_aestronglyMeasurable
      (aestronglyMeasurable_const.sub (measurable_fderiv ℝ y).aestronglyMeasurable)).norm.pow 2
  apply (hi.const_mul (‖J‖ ^ 2)).mono_nonneg hm (Eventually.of_forall fun _ => sq_nonneg _)
  filter_upwards with x
  exact (pow_le_pow_left₀ (norm_nonneg _) (J.le_opNorm _) 2).trans_eq (mul_pow _ _ _)

theorem weak_of_encoded_quadratics (dom : ∀ G, ‖G‖ ≤ ‖J G‖)
    (h : ∀ C : ℝ≥0, ∃ P γ : ℝ, 0 < P ∧ 0 < γ ∧
      ∀ v : E → E, LipschitzWith C v →
        ∃ (y : E → E) (Q : E →L[ℝ] E) (D : ℝ≥0), LipschitzWith D y ∧
          (∀ᵐ x ∂μ.restrict B, fderiv ℝ y x = fderiv ℝ v x) ∧ Q ∈ SO E ∧
          (∫ x in B, ‖Q x - y x‖ ^ 2 ∂μ) ≤
            P * (∫ x in B, infDist (J (fderiv ℝ v x)) (J '' SO E) ∂μ) ^ (1+2*γ) ∧
          (∫ x in B, ‖J (Q - fderiv ℝ y x)‖ ^ 2 ∂μ) ≤
            P * (∫ x in B, infDist (J (fderiv ℝ v x)) (J '' SO E) ∂μ)) :
    WeakSingleWell μ J := by
  intro C
  obtain ⟨P,γ,hP,hγ,H⟩ := h C
  refine ⟨P,γ,hP,hγ,?_⟩
  intro v hv
  obtain ⟨y,Q,D,hy,heq,hQ,hd,hg⟩ := H v hv
  refine ⟨y,Q,D,hy,heq,hQ,hd,?_⟩
  exact (integral_mono (energy_grad_integrable μ hy Q)
    (gradient_encoded_integrable μ J hy Q)
    (fun _ => pow_le_pow_left₀ (norm_nonneg _) (dom _) 2)).trans hg

/-- It suffices to center v by any translation, for example its mean. The
    gradient estimate may then be stated for the original uncentered v. -/
theorem weak_of_translated_quadratics (dom : ∀ G, ‖G‖ ≤ ‖J G‖)
    (h : ∀ C : ℝ≥0, ∃ P γ : ℝ, 0 < P ∧ 0 < γ ∧
      ∀ v : E → E, LipschitzWith C v →
        ∃ (c : E) (Q : E →L[ℝ] E), Q ∈ SO E ∧
          (∫ x in B, ‖Q x - (v x - c)‖ ^ 2 ∂μ) ≤
            P * (∫ x in B, infDist (J (fderiv ℝ v x)) (J '' SO E) ∂μ) ^ (1+2*γ) ∧
          (∫ x in B, ‖J (Q - fderiv ℝ v x)‖ ^ 2 ∂μ) ≤
            P * (∫ x in B, infDist (J (fderiv ℝ v x)) (J '' SO E) ∂μ)) :
    WeakSingleWell μ J := by
  apply weak_of_encoded_quadratics μ J dom
  intro C
  obtain ⟨P,γ,hP,hγ,H⟩ := h C
  refine ⟨P,γ,hP,hγ,?_⟩
  intro v hv
  obtain ⟨c,Q,hQ,hd,hg⟩ := H v hv
  have hy : LipschitzWith C (fun x => v x - c) := by
    apply LipschitzWith.of_dist_le_mul
    intro x z
    rw [dist_eq_norm, sub_sub_sub_cancel_right, ← dist_eq_norm]
    exact hv.dist_le_mul x z
  refine ⟨fun x => v x - c,Q,C,hy,Eventually.of_forall (fun x => ?_),hQ,hd,?_⟩
  · rw [fderiv_sub_const]
  · simpa only [fderiv_sub_const] using hg

end Elastic.Radial
