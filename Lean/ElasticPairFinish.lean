import ElasticMain
import ElasticPairChord

/-! Variance in column coordinates followed by projection of the mean
gradient onto the compact rotation group. -/
noncomputable section
namespace Elastic.PairGain
open MeasureTheory Measure Metric Module Filter Set Elastic.Rank Elastic.MetricLink Elastic.Radial
open scoped RealInnerProductSpace NNReal ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]
local notation "B" => ball (0:E) 1
local notation "U" => μ.restrict B
local notation "mB" => μ.real B
local notation "nE" => (finrank ℝ E : ℝ)

omit [BorelSpace E] in
theorem centered_variance {Y : Type*} [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
    [CompleteSpace Y] {f : E → Y}
    (hf : Integrable f U) (hs : Integrable (fun x => ‖f x‖ ^ 2) U)
    (a : Y) (ha : (∫ x in B, f x ∂μ) = mB • a) :
    Integrable (fun x => ‖a - f x‖ ^ 2) U ∧
    mB * (∫ x in B, ‖a - f x‖ ^ 2 ∂μ) =
      mB * (∫ x in B, ‖f x‖ ^ 2 ∂μ) - ‖∫ x in B, f x ∂μ‖ ^ 2 := by
  have : IsFiniteMeasure U := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hi : Integrable (fun x => 2 * ⟪a,f x⟫) U := (hf.const_inner (𝕜 := ℝ) a).const_mul 2
  have hc : Integrable (fun _ : E => ‖a‖ ^ 2) U := integrable_const _
  simp only [norm_sub_sq_real]
  refine ⟨(hc.sub hi).add hs,?_⟩
  rw [integral_add,integral_sub hc hi,integral_const_mul,integral_inner (𝕜 := ℝ) hf,
    setIntegral_const,smul_eq_mul,ha,real_inner_smul_right,real_inner_self_eq_norm_sq,
    norm_smul,Real.norm_of_nonneg measureReal_nonneg]
  · ring
  · exact hc.sub hi
  · exact hs

variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem column_energy {L : ℝ≥0} {F : E →L[ℝ] E} (hF : ‖F‖ ≤ L) :
    ‖encode b F‖ ^ 2 ≤ nE * (1 + ((L:ℝ)+1)*infDist F (SO E)) := by
  rw [norm_sq]
  have hi (i : ι) : ‖F (b i)‖ ≤ ‖F‖ := by
    simpa only [b.orthonormal.1 i,mul_one] using F.le_opNorm (b i)
  calc
    _ ≤ ∑ _i : ι, (1 + ((L:ℝ)+1)*infDist F (SO E)) :=
      Finset.sum_le_sum fun i _ => (pow_le_pow_left₀ (norm_nonneg _) (hi i) 2).trans
        (expansion_bound hF)
    _ = _ := by
      rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,finrank_eq_card_basis b.toBasis]

omit [BorelSpace E] [μ.IsAddHaarMeasure] in
theorem mean_columns {F : E → E →L[ℝ] E} (hF : Integrable F U) :
    ‖∫ x in B, encode b (F x) ∂μ‖ ^ 2 = ∑ i, ‖∫ x in B, F x (b i) ∂μ‖ ^ 2 := by
  rw [(encode b).integral_comp_comm hF,norm_sq]
  simp only [ContinuousLinearMap.integral_apply hF]

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem project_bound {L : ℝ≥0} {F : E →L[ℝ] E} (hF : ‖F‖ ≤ L)
    {A Q : E →L[ℝ] E} (hQ : infDist A (SO E) = dist A Q) :
    ‖Q-F‖ ^ 2 ≤ 8 * ‖encode b A - encode b F‖ ^ 2 +
      2 * ((L:ℝ)+1) * infDist F (SO E) := by
  have h1 : dist A Q ≤ infDist F (SO E) + dist A F := by
    rw [← hQ]
    exact infDist_le_infDist_add_dist
  have h2 : ‖Q-F‖ ≤ 2 * ‖encode b A - encode b F‖ + infDist F (SO E) := by
    rw [← dist_eq_norm,← dist_eq_norm]
    have ht := dist_triangle Q A F
    rw [dist_comm Q A] at ht
    linarith only [ht,h1,dist_dominates b A F]
  have h3 := mul_le_mul_of_nonneg_right (cost_bound hF) (show 0 ≤ infDist F (SO E)
    from infDist_nonneg)
  refine (pow_le_pow_left₀ (norm_nonneg _) h2 2).trans ?_
  nlinarith only [h3,sq_nonneg (2 * ‖encode b A - encode b F‖ - infDist F (SO E))]

omit [BorelSpace E] in
theorem column_integral {L : ℝ≥0} {F : E → E →L[ℝ] E}
    (hF : Integrable F U) (hL : ∀ x, ‖F x‖ ≤ L) :
    Integrable (fun x => ‖encode b (F x)‖ ^ 2) U ∧
      (∫ x in B, ‖encode b (F x)‖ ^ 2 ∂μ) ≤
        nE * (mB + ((L:ℝ)+1) * (∫ x in B, infDist (F x) (SO E) ∂μ)) := by
  have : IsFiniteMeasure U := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hd : Integrable (fun x => infDist (F x) (SO E)) U :=
    Elastic.Bridge.distance_integrable hF Elastic.Sign.SO_nonempty
  have h1 : Integrable (fun _ : E => (1:ℝ)) U := integrable_const _
  have hb : Integrable (fun x => nE * (1 + ((L:ℝ)+1) * infDist (F x) (SO E))) U :=
    (h1.add (hd.const_mul _)).const_mul _
  have hi : Integrable (fun x => ‖encode b (F x)‖ ^ 2) U := by
    apply hb.mono_nonneg (((encode b).integrable_comp hF).aestronglyMeasurable.norm.pow 2)
      (Eventually.of_forall fun _ => sq_nonneg _)
    exact Eventually.of_forall fun x => column_energy b (hL x)
  refine ⟨hi,(integral_mono hi hb fun x => column_energy b (hL x)).trans_eq ?_⟩
  rw [integral_const_mul,integral_add h1 (hd.const_mul _),setIntegral_const,
    smul_eq_mul,mul_one,integral_const_mul]

omit [BorelSpace E] in
theorem variance_bound {L : ℝ≥0} {D : ℝ} {F : E → E →L[ℝ] E}
    (hF : Integrable F U) (hL : ∀ x, ‖F x‖ ≤ L)
    (h : nE * mB ^ 2 ≤ (∑ i, ‖∫ x in B, F x (b i) ∂μ‖ ^ 2) +
      D * (∫ x in B, infDist (F x) (SO E) ∂μ)) (A : E →L[ℝ] E)
    (ha : (∫ x in B, F x ∂μ) = mB • A) :
    Integrable (fun x => ‖encode b A - encode b (F x)‖ ^ 2) U ∧
    (∫ x in B, ‖encode b A - encode b (F x)‖ ^ 2 ∂μ) ≤
      (nE * ((L:ℝ)+1) + D/mB) * (∫ x in B, infDist (F x) (SO E) ∂μ) := by
  have hm : 0 < mB := ENNReal.toReal_pos (measure_ball_pos μ _ zero_lt_one).ne'
    measure_ball_lt_top.ne
  obtain ⟨hi,he⟩ := column_integral μ b hF hL
  have ham : (∫ x in B, encode b (F x) ∂μ) = mB • encode b A := by
    rw [(encode b).integral_comp_comm hF,ha,map_smul]
  obtain ⟨hv,ht⟩ := centered_variance μ ((encode b).integrable_comp hF) hi (encode b A) ham
  rw [mean_columns μ b hF] at ht
  refine ⟨hv,(mul_le_mul_iff_right₀ hm).mp ?_⟩
  rw [ht]
  rw [← mul_assoc mB, mul_add mB, mul_div_cancel₀ _ hm.ne']
  linarith only [mul_le_mul_of_nonneg_left he hm.le,h]

/-- A lower bound on the squared Frobenius norm of the integrated
gradient gives a rotation with a linear integral error estimate. -/
theorem finish (L : ℝ≥0) (D : ℝ) (hD : 0 < D) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : E → E, LipschitzWith L v →
      nE * mB ^ 2 ≤ (∑ i, ‖∫ x in B, fderiv ℝ v x (b i) ∂μ‖ ^ 2) +
        D * (∫ x in B, infDist (fderiv ℝ v x) (SO E) ∂μ) →
      ∃ Q ∈ SO E, (∫ x in B, ‖Q-fderiv ℝ v x‖ ^ 2 ∂μ) ≤
        C * (∫ x in B, infDist (fderiv ℝ v x) (SO E) ∂μ) := by
  have hm : 0 < mB := ENNReal.toReal_pos (measure_ball_pos μ _ zero_lt_one).ne'
    measure_ball_lt_top.ne
  refine ⟨8 * (nE * ((L:ℝ)+1) + D/mB) + 2 * ((L:ℝ)+1), by positivity, ?_⟩
  intro v hv h
  have : IsFiniteMeasure U := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let F := fderiv ℝ v
  let A := mB⁻¹ • ∫ x in B, F x ∂μ
  have ha : (∫ x in B, F x ∂μ) = mB • A := (smul_inv_smul₀ hm.ne' _).symm
  have hF : Integrable F U := derivative_integrable hv
  have hL (x : E) : ‖F x‖ ≤ L := norm_fderiv_le_of_lipschitz ℝ hv
  obtain ⟨hi,hv'⟩ := variance_bound μ b hF hL h A ha
  obtain ⟨Q,hQ,hd⟩ := compact_SO.exists_infDist_eq_dist Elastic.Sign.SO_nonempty A
  have hid : Integrable (fun x => infDist (F x) (SO E)) U :=
    Elastic.Bridge.distance_integrable hF Elastic.Sign.SO_nonempty
  have hb : (∫ x in B, ‖Q-F x‖ ^ 2 ∂μ) ≤
      ∫ x in B, 8 * ‖encode b A - encode b (F x)‖ ^ 2 +
        2 * ((L:ℝ)+1) * infDist (F x) (SO E) ∂μ :=
    integral_mono (energy_grad_integrable μ hv Q)
      ((hi.const_mul _).add (hid.const_mul _)) fun x => project_bound b (hL x) hd
  rw [integral_add (hi.const_mul _) (hid.const_mul _),integral_const_mul,integral_const_mul] at hb
  refine ⟨Q,hQ,hb.trans ?_⟩
  rw [add_mul,mul_assoc 8]
  exact add_le_add (mul_le_mul_of_nonneg_left hv' (by norm_num)) le_rfl

end Elastic.PairGain
