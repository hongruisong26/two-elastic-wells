import ElasticRigidCost

open MeasureTheory Metric Filter Set Module Elastic.Rank Elastic.Good Elastic.Radial
open scoped Topology ENNReal NNReal
noncomputable section
namespace Elastic.Rigid
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

local notation "B" => ball (0:E) 1
local notation "J" => ContinuousLinearMap.id ℝ (E →L[ℝ] E)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
theorem rotError_id (F : E →L[ℝ] E) : rotError J F = infDist F (SO E) := by
  change infDist F (id '' SO E) = _
  rw [image_id]

omit [BorelSpace E] [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure μ] [Nontrivial E] in
/-- The single-well step here uses only the gradient half of the two
    quadratic estimates. It applies to the replacement itself. -/
theorem derivative_estimate (hs : WeakSingleWell μ J) (C : ℝ≥0) :
    ∃ P : ℝ, 0 < P ∧ ∀ v : E → E, LipschitzWith C v →
      ∃ Q ∈ SO E, (∫ x in B, ‖Q - fderiv ℝ v x‖ ^ 2 ∂μ) ≤
        P * (∫ x in B, infDist (fderiv ℝ v x) (SO E) ∂μ) := by
  obtain ⟨P,γ,hP,_,H⟩ := hs C
  refine ⟨P,hP,?_⟩
  intro v hv
  obtain ⟨y,Q,D,_,he,hQ,_,hg⟩ := H v hv
  refine ⟨Q,hQ,?_⟩
  simp only [rotError_id] at hg
  refine le_trans (le_of_eq (integral_congr_ae ?_)) hg
  filter_upwards [he] with x hx
  rw [hx]

/-- Quantitative rigidity on the unit ball. No boundedness or uniform
    integrability of the original gradient is assumed. The first term
    pays for the exceptional set; the second is the L²-to-L¹ estimate. -/
theorem unit_bound (hs : WeakSingleWell μ J) :
    ∃ A H : ℝ, 0 < A ∧ 0 ≤ H ∧
    ∀ (f : E → E) (G : E → E →L[ℝ] E), IntegrableOn f B μ → IntegrableOn G B μ →
      Nonempty (StrongApprox μ f G) →
      ∃ Q ∈ SO E, (∫ x in B, ‖G x - Q‖ ∂μ) ≤
        A * (∫ x in B, infDist (G x) (SO E) ∂μ) +
        H * √(∫ x in B, infDist (G x) (SO E) ∂μ) := by
  let _ : IsFiniteMeasure (μ.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hne : (SO E).Nonempty := Elastic.Sign.SO_nonempty
  obtain ⟨C,cut⟩ := truncation_of_approx μ E compact_SO hne
  obtain ⟨P,hP,quad⟩ := derivative_estimate μ hs C
  let A := 1 + (1 + (C:ℝ)) * 4 ^ finrank ℝ E
  have hA : 0 < A := by unfold A; positivity
  let H := √((μ.restrict B).real univ) * √(P * (1+A))
  refine ⟨A,H,hA,by unfold H; positivity,?_⟩
  rintro f G hf hg ⟨a⟩
  obtain ⟨v,S,hm,hv,he,hsize⟩ := cut f G hf hg (a.image J (fun _ => le_rfl) hg)
  have ha := Elastic.Locality.local_gradient a hf hg C v S hm hv he
  have iv : Integrable (fderiv ℝ v) (μ.restrict B) := derivative_integrable hv
  let d := ∫ x in B, infDist (G x) (SO E) ∂μ
  have hq (Q : E →L[ℝ] E) (hQ : Q ∈ SO E) : ‖Q‖ ≤ 1 := by
    apply Q.opNorm_le_bound zero_le_one
    intro x
    rw [hQ.2,one_mul]
  have hd : (∫ x in B, ‖G x - fderiv ℝ v x‖ ∂μ) ≤ A*d :=
    replacement_error hg iv compact_SO hne C.coe_nonneg
      (fun x => norm_fderiv_le_of_lipschitz ℝ hv) hq hm ha hsize
  have hd' : (∫ x in B, infDist (fderiv ℝ v x) (SO E) ∂μ) ≤ (1+A)*d :=
    (distance_transfer hg iv hne).trans
      ((add_le_add (le_refl d) hd).trans_eq (by ring))
  obtain ⟨Q,hQ,hgQ⟩ := quad v hv
  have hsQ : (∫ x in B, ‖Q - fderiv ℝ v x‖ ^ 2 ∂μ) ≤ P * (1+A) * d :=
    hgQ.trans ((mul_le_mul_of_nonneg_left hd' hP.le).trans_eq (mul_assoc _ _ _).symm)
  have iQ : Integrable (fun _ : E => Q) (μ.restrict B) := integrable_const _
  have iQv : Integrable (fun x => ‖Q - fderiv ℝ v x‖) (μ.restrict B) := (iQ.sub iv).norm
  have iGv : Integrable (fun x => ‖G x - fderiv ℝ v x‖) (μ.restrict B) := (hg.sub iv).norm
  have hQv : (∫ x in B, ‖Q - fderiv ℝ v x‖ ∂μ) ≤ H * √d := by
    have hroot := integral_le_root iQv (fun _ => norm_nonneg _) (energy_grad_integrable μ hv Q)
    refine hroot.trans ?_
    unfold H
    rw [mul_assoc,← Real.sqrt_mul (show 0 ≤ P * (1+A) by positivity)]
    exact mul_le_mul_of_nonneg_left (Real.sqrt_le_sqrt hsQ) (Real.sqrt_nonneg _)
  refine ⟨Q,hQ,le_trans ?_ (add_le_add hd hQv)⟩
  rw [← integral_add iGv iQv]
  apply integral_mono (hg.sub iQ).norm (iGv.add iQv)
  intro x
  change ‖G x - Q‖ ≤ ‖G x - fderiv ℝ v x‖ + ‖Q - fderiv ℝ v x‖
  rw [norm_sub_rev Q]
  exact norm_sub_le_norm_sub_add_norm_sub _ _ _

end Elastic.Rigid
