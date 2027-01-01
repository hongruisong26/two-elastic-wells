import ElasticDirectEnergy
import ElasticKornExact
import ElasticEnergyFrob
import ElasticCovChord

/-! Single-well estimates with normalized averages. The minimizing
rotation is the same in the gradient and the displacement estimates. -/
noncomputable section
namespace Elastic.QSingle
open MeasureTheory Measure Metric Module Filter Set Elastic.Rank Elastic.Radial Elastic.MetricLink
open scoped RealInnerProductSpace NNReal ENNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]
  {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
local notation "B" => ball (0:E) 1
local notation "J" => encode b
local notation "nE" => finrank ℝ E
local notation "pE" => (1 + 1 / ((finrank ℝ E:ℝ)+1) : ℝ)
local notation "mB" => μ.real B

omit [Nontrivial E] in
theorem distance {v : E → E} {L : ℝ≥0} (hv : LipschitzWith L v) :
    (⨍ x in B, infDist (fderiv ℝ v x) (SO E) ∂μ) ≤
      ⨍ x in B, infDist (J (fderiv ℝ v x)) (J '' SO E) ∂μ := by
  have : IsFiniteMeasure (μ.restrict B) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hi : IntegrableOn (fderiv ℝ v) B μ := derivative_integrable hv
  simp only [setAverage_eq,smul_eq_mul]
  refine mul_le_mul_of_nonneg_left (integral_mono
    (Elastic.Bridge.distance_integrable hi Elastic.Sign.SO_nonempty)
    (Elastic.Bridge.distance_integrable ((J).integrable_comp hi)
      (Elastic.Sign.SO_nonempty.image J)) ?_) (inv_nonneg.mpr measureReal_nonneg)
  intro x
  refine (le_infDist (Elastic.Sign.SO_nonempty.image J)).mpr ?_
  rintro _ ⟨R,hR,rfl⟩
  exact (infDist_le_dist_of_mem hR).trans (dist_dominates b _ _)

set_option maxHeartbeats 800000 in
theorem base (L : ℝ≥0) : ∃ T : ℝ, 0 < T ∧ ∀ v : E → E, LipschitzWith L v →
    ∃ Q ∈ SO E,
      (⨍ x in B, ‖Q - fderiv ℝ v x‖ ^ 2 ∂μ) ≤
        T * (⨍ x in B, infDist (J (fderiv ℝ v x)) (J '' SO E) ∂μ) ∧
      (⨍ x in B, ‖Q x - (v x - ⨍ y in B, v y ∂μ)‖ ^ 2 ∂μ) ≤
        T * (⨍ x in B, infDist (J (fderiv ℝ v x)) (J '' SO E) ∂μ) ^ pE := by
  obtain ⟨K,hK,best⟩ := Elastic.Single.best_gradient μ (Elastic.Direct.rotation_energy μ) L
  let A := K + ((L:ℝ)+1)
  let H := Elastic.Korn.gainCoeff nE (1+(L:ℝ)) (4*2^nE) (1/((nE:ℝ)+2))
  have hA : 0 < A := by unfold A; positivity
  have hH : 0 < H := by unfold H Elastic.Korn.gainCoeff; positivity
  refine ⟨max K (H*A^pE),hK.trans_le (le_max_left ..),?_⟩
  intro v hv
  let d := ⨍ y in B, v y ∂μ
  let w := fun x => v x - d
  have hw : LipschitzWith L w := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    unfold w
    rw [dist_eq_norm,sub_sub_sub_cancel_right,← dist_eq_norm]
    exact hv.dist_le_mul x y
  have hm := Elastic.Korn.mass μ
  have hz : (∫ x in B, w x ∂μ) = 0 := by
    unfold w d
    rw [integral_sub (Elastic.Korn.ci hv.continuous) (integrableOn_const measure_ball_lt_top.ne),
      setIntegral_const,setAverage_eq,smul_inv_smul₀ hm.ne',sub_self]
  obtain ⟨Q,hQ,hmin⟩ := Elastic.Variation.exists_minimum μ hw.continuous
  have hg := best w hw hz Q hmin
  have hd := Elastic.Korn.gain_average μ hw hz hQ hmin
  have hder (x) : fderiv ℝ w x = fderiv ℝ v x := by unfold w; rw [fderiv_sub_const]
  simp only [hder] at hg hd
  let t := ⨍ x in B, infDist (J (fderiv ℝ v x)) (J '' SO E) ∂μ
  have ht : 0 ≤ t := by
    unfold t
    rw [setAverage_eq,smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr hm.le) (integral_nonneg fun _ => infDist_nonneg)
  have hdist := distance μ b hv
  have hg' : (⨍ x in B, ‖Q - fderiv ℝ v x‖ ^ 2 ∂μ) ≤ K * t := by
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hdist hK.le)
    simp only [setAverage_eq,smul_eq_mul]
    rw [mul_left_comm K]
    exact mul_le_mul_of_nonneg_left hg (inv_nonneg.mpr hm.le)
  refine ⟨Q,hQ,hg'.trans (mul_le_mul_of_nonneg_right (le_max_left ..) ht),hd.trans ?_⟩
  have hx : (⨍ x in B, ‖Q - fderiv ℝ v x‖ ^ 2 ∂μ) +
      ((L:ℝ)+1) * (⨍ x in B, infDist (fderiv ℝ v x) (SO E) ∂μ) ≤ A * t := by
    unfold A
    rw [add_mul K]
    exact add_le_add hg' (mul_le_mul_of_nonneg_left hdist (by positivity))
  have hp : 0 ≤ (⨍ x in B, ‖Q - fderiv ℝ v x‖ ^ 2 ∂μ) +
      ((L:ℝ)+1) * (⨍ x in B, infDist (fderiv ℝ v x) (SO E) ∂μ) := by
    simp only [setAverage_eq,smul_eq_mul]
    exact add_nonneg (mul_nonneg (by positivity) (integral_nonneg fun _ => sq_nonneg _))
      (mul_nonneg (by positivity) (mul_nonneg (by positivity)
        (integral_nonneg fun _ => infDist_nonneg)))
  refine (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow hp hx (by positivity : 0 ≤ pE)) hH.le).trans ?_
  rw [Real.mul_rpow hA.le ht,← mul_assoc]
  exact mul_le_mul_of_nonneg_right (le_max_right ..) (Real.rpow_nonneg ht _)

omit [Nontrivial E] in
theorem encoded_average {v : E → E} {L : ℝ≥0} (hv : LipschitzWith L v) (Q : E →L[ℝ] E) :
    (⨍ x in B, ‖J (Q-fderiv ℝ v x)‖ ^ 2 ∂μ) ≤
      ‖J‖ ^ 2 * (⨍ x in B, ‖Q-fderiv ℝ v x‖ ^ 2 ∂μ) := by
  have hi := energy_grad_integrable μ hv Q
  simp only [setAverage_eq,smul_eq_mul]
  rw [mul_left_comm (‖J‖ ^ 2)]
  refine mul_le_mul_of_nonneg_left ?_ (inv_nonneg.mpr measureReal_nonneg)
  rw [← integral_const_mul]
  refine integral_mono (gradient_encoded_integrable μ J hv Q) (hi.const_mul _) fun x => ?_
  exact (pow_le_pow_left₀ (norm_nonneg _) ((J).le_opNorm _) 2).trans_eq (mul_pow _ _ _)

set_option maxHeartbeats 750000 in
theorem single (L : ℝ≥0) : ∃ C : ℝ, 0 < C ∧ ∀ v : E → E, LipschitzWith L v →
    ∃ Q ∈ SO E,
      (⨍ x in B, ‖J (Q - fderiv ℝ v x)‖ ^ 2 ∂μ) ≤
        C * (⨍ x in B, infDist (J (fderiv ℝ v x)) (J '' SO E) ∂μ) ∧
      (⨍ x in B, ‖Q x - (v x - ⨍ y in B, v y ∂μ)‖ ^ 2 ∂μ) ≤
        C * (⨍ x in B, infDist (J (fderiv ℝ v x)) (J '' SO E) ∂μ) ^ pE ∧
      ∀ e : E, ‖e‖ = 1 →
        (⨍ x in B, |1 - ⟪Q e,fderiv ℝ v x e⟫| ∂μ) ≤
          C * (⨍ x in B, infDist (J (fderiv ℝ v x)) (J '' SO E) ∂μ) := by
  obtain ⟨T,hT,h⟩ := base μ b L
  let C := ‖J‖ ^ 2 * T + (T + ((L:ℝ)+1))
  have hc : 0 < C := by unfold C; positivity
  refine ⟨C,hc,?_⟩
  intro v hv
  obtain ⟨Q,hQ,hg,hd⟩ := h v hv
  let t := ⨍ x in B, infDist (J (fderiv ℝ v x)) (J '' SO E) ∂μ
  have ht : 0 ≤ t := by
    unfold t
    rw [setAverage_eq,smul_eq_mul]
    exact mul_nonneg (inv_nonneg.mpr measureReal_nonneg) (integral_nonneg fun _ => infDist_nonneg)
  have h1 : ‖J‖ ^ 2 * T ≤ C := le_add_of_nonneg_right (by positivity)
  have h2 : T + ((L:ℝ)+1) ≤ C := le_add_of_nonneg_left (by positivity)
  have h3 : T ≤ C := (le_add_of_nonneg_right (by positivity : 0 ≤ (L:ℝ)+1)).trans h2
  refine ⟨Q,hQ,(encoded_average μ b hv Q).trans ?_,
    hd.trans (mul_le_mul_of_nonneg_right h3 (Real.rpow_nonneg ht _)),?_⟩
  · refine (mul_le_mul_of_nonneg_left hg (sq_nonneg _)).trans ?_
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right h1 ht
  · intro e he
    have hdiag := (integrated_diagonal μ J (dominates b) hv hv
      (Eventually.of_forall fun _ => rfl) hQ e he).2
    have hm := Elastic.Korn.mass μ
    have h4 : 2 * (⨍ x in B, |1 - ⟪Q e,fderiv ℝ v x e⟫| ∂μ) ≤
        (⨍ x in B, ‖Q-fderiv ℝ v x‖ ^ 2 ∂μ) + ((L:ℝ)+1) * t := by
      unfold t
      simp only [setAverage_eq,smul_eq_mul]
      rw [mul_left_comm (2:ℝ),mul_left_comm ((L:ℝ)+1),← mul_add]
      exact mul_le_mul_of_nonneg_left hdiag (inv_nonneg.mpr hm.le)
    have h5 : (T + ((L:ℝ)+1))*t ≤ C*t := mul_le_mul_of_nonneg_right h2 ht
    change (⨍ x in B, ‖Q-fderiv ℝ v x‖ ^ 2 ∂μ) ≤ T*t at hg
    change _ ≤ C*t
    linarith only [h4,h5,hg,mul_nonneg hc.le ht]

end Elastic.QSingle
