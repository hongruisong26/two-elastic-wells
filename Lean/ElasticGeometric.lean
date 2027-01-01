import ElasticBest

open MeasureTheory Metric Filter Set Module Elastic.Rank Elastic.Radial
open scoped RealInnerProductSpace Topology ENNReal NNReal
noncomputable section
namespace Elastic.Single
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]
local notation "B" => ball (0:E) 1
local notation "Iop" => ContinuousLinearMap.id ℝ (E →L[ℝ] E)

variable {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z]

/-- Unit-ball L² geometric rigidity, restricted to global Lipschitz maps. -/
def GeometricRigidity (J : (E →L[ℝ] E) →L[ℝ] Z) : Prop :=
  ∃ P : ℝ, 0 < P ∧ ∀ (L : ℝ≥0) (v : E → E), LipschitzWith L v →
    ∃ Q ∈ SO E, (∫ x in B, ‖J (Q - fderiv ℝ v x)‖ ^ 2 ∂μ) ≤
      P * (∫ x in B, (rotError J (fderiv ℝ v x))^2 ∂μ)

/-- Weaker form allowing the constant to depend on the Lipschitz bound. -/
def RotationEnergy : Prop :=
  ∀ L : ℝ≥0, ∃ P : ℝ, 0 < P ∧ ∀ v : E → E, LipschitzWith L v →
    ∃ Q ∈ SO E, (∫ x in B, ‖Q - fderiv ℝ v x‖^2 ∂μ) ≤
      P * (∫ x in B, infDist (fderiv ℝ v x) (SO E) ∂μ)

omit [Nontrivial E] in
theorem linear_bound {L : ℝ≥0} {v : E → E} (hv : LipschitzWith L v)
    (J : (E →L[ℝ] E) →L[ℝ] Z) :
    (∫ x in B, (rotError J (fderiv ℝ v x))^2 ∂μ) ≤
      (‖J‖^2 * ((L:ℝ)+1)) * (∫ x in B, infDist (fderiv ℝ v x) (SO E) ∂μ) := by
  let _ : IsFiniteMeasure (μ.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have ig : IntegrableOn (fderiv ℝ v) B μ := derivative_integrable hv
  let d := fun x => infDist (fderiv ℝ v x) (SO E)
  let D := fun x => rotError J (fderiv ℝ v x)
  have id : IntegrableOn d B μ := Elastic.Bridge.distance_integrable ig Elastic.Sign.SO_nonempty
  have iD : IntegrableOn D B μ :=
    Elastic.Bridge.distance_integrable (J.integrable_comp ig) (Elastic.Sign.SO_nonempty.image J)
  obtain ⟨R,hR⟩ := (Elastic.Sign.SO_nonempty : (SO E).Nonempty)
  have hR1 : ‖R‖ ≤ 1 := R.opNorm_le_bound zero_le_one (fun x => by rw [hR.2,one_mul])
  have bound (x : E) : D x ^ 2 ≤ ‖J‖ ^ 2 * ((L:ℝ)+1) * d x := by
    have he : D x ≤ ‖J‖ * d x := by
      simpa only [Elastic.Rigid.rotError_id] using
        Elastic.Rigid.error_compare J Iop J.le_opNorm (fderiv ℝ v x)
    have h1 : d x ≤ (L:ℝ) + 1 := by
      apply (infDist_le_dist_of_mem hR).trans
      rw [dist_eq_norm]
      exact (norm_sub_le ..).trans (add_le_add (norm_fderiv_le_of_lipschitz ℝ hv) hR1)
    apply (pow_le_pow_left₀ (show 0 ≤ D x from infDist_nonneg) he 2).trans
    rw [mul_pow,mul_assoc,sq (d x)]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right h1 infDist_nonneg)
      (sq_nonneg _)
  let T := ‖J‖^2 * ((L:ℝ)+1)
  have ih : IntegrableOn (fun x => D x ^ 2) B μ :=
    (id.const_mul T).mono_nonneg (iD.aestronglyMeasurable.pow 2)
      (Eventually.of_forall fun _ => sq_nonneg _) (Eventually.of_forall bound)
  rw [← integral_const_mul]
  exact integral_mono ih (id.const_mul T) bound

omit [Nontrivial E] in
theorem rigidity_to_energy (J : (E →L[ℝ] E) →L[ℝ] Z) (dom : ∀ F, ‖F‖ ≤ ‖J F‖)
    (h : GeometricRigidity μ J) : RotationEnergy μ := by
  obtain ⟨P,hp,H⟩ := h
  intro L
  let N := P*(‖J‖^2 * ((L:ℝ)+1))
  refine ⟨N+1,by unfold N; positivity,?_⟩
  intro v hv
  obtain ⟨Q,hQ,hi⟩ := H L v hv
  refine ⟨Q,hQ,?_⟩
  apply le_trans _ (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
    (integral_nonneg fun _ => infDist_nonneg))
  unfold N
  rw [mul_assoc]
  apply le_trans _ (hi.trans (mul_le_mul_of_nonneg_left (linear_bound μ hv J) hp.le))
  exact integral_mono (energy_grad_integrable μ hv Q)
    (gradient_encoded_integrable μ J hv Q)
    (fun _ => pow_le_pow_left₀ (norm_nonneg _) (dom _) 2)

end Elastic.Single
end
