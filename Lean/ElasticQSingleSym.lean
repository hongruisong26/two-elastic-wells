import ElasticQSingle

/-! Polarization and summation of the symmetric part in Frobenius norm. -/
noncomputable section
namespace Elastic.QSingle
open MeasureTheory Measure Metric Module Filter Set Elastic.Rank Elastic.Radial Elastic.MetricLink
open scoped RealInnerProductSpace NNReal ENNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E]
local notation "M" => E →L[ℝ] E
local notation "B" => ball (0:E) 1
local notation "nE" => (finrank ℝ E : ℝ)
local notation "pE" => (1 + 1 / ((finrank ℝ E:ℝ)+1) : ℝ)

def symPart (Q F : M) : M :=
  let A := (ContinuousLinearMap.adjoint Q).comp (Q-F)
  (2:ℝ)⁻¹ • (A + ContinuousLinearMap.adjoint A)

theorem entry_bound {L : ℝ≥0} {Q F : M} (hq : Q ∈ SO E) (hf : ‖F‖ ≤ L)
    {e w : E} (he : ‖e‖ = 1) (hw : ‖w‖ = 1) :
    |⟪e,symPart Q F w⟫| ≤ ‖Q-F‖ ^ 2 + ((L:ℝ)+1) * infDist F (SO E) := by
  let q := fun y => ⟪Q y,(Q-F) y⟫
  have h : 4 * ⟪e,symPart Q F w⟫ = q (e+w) - q (e-w) := by
    simp only [symPart,smul_apply,add_apply,real_inner_smul_right,inner_add_right,
      ContinuousLinearMap.adjoint_inner_right,ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.adjoint_inner_left,q,map_add,map_sub,inner_add_left,
      inner_sub_left,inner_sub_right]
    rw [real_inner_comm (Q w)]
    ring
  have h1 := abs_sub (q (e+w)) (q (e-w))
  rw [← h,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<4)] at h1
  have h2 := h1.trans (add_le_add (Elastic.Covariance.directional hq hf (e+w))
    (Elastic.Covariance.directional hq hf (e-w)))
  rw [← add_mul,parallelogram_law_with_norm ℝ,he,hw] at h2
  linarith only [h2]

variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
local notation "J" => encode b
theorem sym_bound {L : ℝ≥0} {Q F : M} (hq : Q ∈ SO E) (hf : ‖F‖ ≤ L) :
    ‖J (symPart Q F)‖ ≤ nE * (‖Q-F‖ ^ 2 + ((L:ℝ)+1) * infDist F (SO E)) := by
  let d := ‖Q-F‖ ^ 2 + ((L:ℝ)+1) * infDist F (SO E)
  have hd : 0 ≤ d := add_nonneg (sq_nonneg _) (mul_nonneg (by positivity) infDist_nonneg)
  apply (sq_le_sq₀ (norm_nonneg _) (mul_nonneg (by positivity) hd)).mp
  rw [entries_sq b b]
  calc
    _ ≤ ∑ _i : ι, ∑ _j : ι, d^2 := by
      refine Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun j _ => ?_
      rw [← sq_abs]
      exact pow_le_pow_left₀ (abs_nonneg _) (entry_bound hq hf
        (b.orthonormal.1 i) (b.orthonormal.1 j)) _
    _ = _ := by
      simp only [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,finrank_eq_card_basis b.toBasis]
      unfold d
      ring

variable [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

omit [Nontrivial E] in
theorem energy_bound {v : E → E} {L : ℝ≥0} (hv : LipschitzWith L v)
    {Q : M} (hq : Q ∈ SO E) :
    (⨍ x in B, ‖J (Q-fderiv ℝ v x)‖ ^ 2 + ‖J (symPart Q (fderiv ℝ v x))‖ ∂μ) ≤
      (‖J‖^2+nE) * (⨍ x in B, ‖Q-fderiv ℝ v x‖ ^ 2 ∂μ) +
      (nE * ((L:ℝ)+1)) * (⨍ x in B, infDist (fderiv ℝ v x) (SO E) ∂μ) := by
  have : IsFiniteMeasure (μ.restrict B) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hg := energy_grad_integrable μ hv Q
  have hd : IntegrableOn (fun x => infDist (fderiv ℝ v x) (SO E)) B μ :=
    Elastic.Bridge.distance_integrable (derivative_integrable hv) Elastic.Sign.SO_nonempty
  have hi : IntegrableOn (fun x => (‖J‖^2+nE) * ‖Q-fderiv ℝ v x‖ ^ 2 +
      nE * ((L:ℝ)+1) * infDist (fderiv ℝ v x) (SO E)) B μ :=
    (hg.const_mul _).add (hd.const_mul _)
  simp only [setAverage_eq,smul_eq_mul]
  rw [mul_left_comm (‖J‖^2+nE),mul_left_comm (nE*((L:ℝ)+1)),← mul_add]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr measureReal_nonneg)
  rw [← integral_const_mul,← integral_const_mul (nE*((L:ℝ)+1)),
    ← integral_add (hg.const_mul _) (hd.const_mul _)]
  have hp (x : E) : ‖J (Q-fderiv ℝ v x)‖ ^ 2 + ‖J (symPart Q (fderiv ℝ v x))‖ ≤
      (‖J‖^2+nE) * ‖Q-fderiv ℝ v x‖ ^ 2 +
      nE * ((L:ℝ)+1) * infDist (fderiv ℝ v x) (SO E) := by
    have h1 := (pow_le_pow_left₀ (norm_nonneg _) ((J).le_opNorm (Q-fderiv ℝ v x)) 2).trans_eq
      (mul_pow _ _ _)
    have h2 := sym_bound b hq (norm_fderiv_le_of_lipschitz ℝ hv (x₀ := x))
    linarith only [h1,h2]
  refine integral_mono (hi.mono_nonneg ?_ (Eventually.of_forall fun _ =>
    add_nonneg (sq_nonneg _) (norm_nonneg _)) (Eventually.of_forall hp)) hi hp
  have hc : Continuous (symPart Q) := by
    unfold symPart
    fun_prop
  exact (gradient_encoded_integrable μ J hv Q).aestronglyMeasurable.add
    (((J).continuous.comp hc).comp_aestronglyMeasurable
      (measurable_fderiv ℝ v).aestronglyMeasurable).norm

theorem full (L : ℝ≥0) : ∃ C : ℝ, 0 < C ∧ ∀ v : E → E, LipschitzWith L v →
    ∃ Q ∈ SO E,
      (⨍ x in B, ‖J (Q-fderiv ℝ v x)‖ ^ 2 + ‖J (symPart Q (fderiv ℝ v x))‖ ∂μ) ≤
        C * (⨍ x in B, infDist (J (fderiv ℝ v x)) (J '' SO E) ∂μ) ∧
      (⨍ x in B, ‖Q x - (v x - ⨍ y in B, v y ∂μ)‖ ^ 2 ∂μ) ≤
        C * (⨍ x in B, infDist (J (fderiv ℝ v x)) (J '' SO E) ∂μ) ^ pE := by
  obtain ⟨T,hT,h⟩ := base μ b L
  let C := (‖J‖^2+nE)*T + nE*((L:ℝ)+1)
  refine ⟨max C T,hT.trans_le (le_max_right ..),?_⟩
  intro v hv
  obtain ⟨Q,hQ,hg,hd⟩ := h v hv
  let t := ⨍ x in B, infDist (J (fderiv ℝ v x)) (J '' SO E) ∂μ
  have ht : 0 ≤ t := by
    unfold t
    rw [setAverage_eq,smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg) (integral_nonneg fun _ => infDist_nonneg)
  refine ⟨Q,hQ,(energy_bound b μ hv hQ).trans ?_,
    hd.trans (mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg ht _))⟩
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (le_max_left C T) ht)
  unfold C
  rw [add_mul _ (nE*((L:ℝ)+1)),mul_assoc (‖J‖^2+nE)]
  exact add_le_add (mul_le_mul_of_nonneg_left hg (by positivity))
    (mul_le_mul_of_nonneg_left (distance μ b hv) (by positivity))

end Elastic.QSingle
