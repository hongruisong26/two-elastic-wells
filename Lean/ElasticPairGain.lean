import ElasticCovExact
import Mathlib.MeasureTheory.Integral.Prod

/-! A lower bound for the cross moment from a one-sided estimate of
the mean squared expansion on pairs and a lower bound on the variance. -/
noncomputable section
namespace Elastic.PairGain
open MeasureTheory Measure Metric Module Set Filter Elastic.Covariance
open scoped RealInnerProductSpace NNReal ENNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]
local notation "B" => ball (0:E) 1
local notation "U" => μ.restrict B
local notation "P" => Measure.prod U U
local notation "mB" => μ.real B
local notation "nE" => (finrank ℝ E : ℝ)
local notation "cB" => μ.real B / ((finrank ℝ E : ℝ)+2)

theorem ci {Y : Type*} [NormedAddCommGroup Y] {f : E → Y} (h : Continuous f) :
    Integrable f U :=
  (h.continuousOn.integrableOn_compact (isCompact_closedBall (0:E) 1)).mono_set
    ball_subset_closedBall

theorem ci2 {f : E × E → ℝ} (h : Continuous f) : Integrable f P := by
  rw [Measure.prod_restrict]
  exact (h.continuousOn.integrableOn_compact
    ((isCompact_closedBall (0:E) 1).prod (isCompact_closedBall (0:E) 1))).mono_set
      (Set.prod_mono ball_subset_closedBall ball_subset_closedBall)

theorem left_integral {f : E → E} (hf : Continuous f) (u : E) :
    (∫ x in B, ⟪u,f x⟫ ∂μ) = ⟪u,∫ x in B, f x ∂μ⟫ :=
  (innerSL ℝ u).integral_comp_comm (ci μ hf)

theorem right_integral {f : E → E} (hf : Continuous f) (u : E) :
    (∫ x in B, ⟪f x,u⟫ ∂μ) = ⟪∫ x in B, f x ∂μ,u⟫ := by
  simp only [real_inner_comm u, left_integral μ hf]

theorem pair_inner {f g : E → E} (hf : Continuous f) (hg : Continuous g) :
    (∫ z : E × E, ⟪f z.1,g z.2⟫ ∂P) =
      ⟪∫ x in B, f x ∂μ,∫ y in B, g y ∂μ⟫ := by
  have : IsFiniteMeasure U := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have hi : Integrable (fun z : E × E => ⟪f z.1,g z.2⟫) P :=
    ci2 μ ((hf.comp continuous_fst).inner (hg.comp continuous_snd))
  rw [integral_prod _ hi]
  simp only [left_integral μ hg,right_integral μ hf]

theorem weighted_mass {s : E → ℝ} (hs : Continuous s) :
    (∫ z : E × E, (1+⟪z.1,z.2⟫) * (s z.1 + s z.2) ∂P) = 2 * mB * ∫ x in B, s x ∂μ := by
  have : IsFiniteMeasure U := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  let f := fun x => s x • x
  have hf : Continuous f := hs.smul continuous_id
  have h (z : E × E) : (1+⟪z.1,z.2⟫) * (s z.1 + s z.2) =
      (s z.1 + s z.2) + (⟪f z.1,z.2⟫ + ⟪z.1,f z.2⟫) := by
    simp only [f,real_inner_smul_left,real_inner_smul_right]
    ring
  have h1 : Integrable (fun z : E × E => s z.1) P := ci2 μ (hs.comp continuous_fst)
  have h2 : Integrable (fun z : E × E => s z.2) P := ci2 μ (hs.comp continuous_snd)
  have h3 : Integrable (fun z : E × E => ⟪f z.1,z.2⟫) P :=
    ci2 μ ((hf.comp continuous_fst).inner continuous_snd)
  have h4 : Integrable (fun z : E × E => ⟪z.1,f z.2⟫) P :=
    ci2 μ (continuous_fst.inner (hf.comp continuous_snd))
  have hi : Continuous (fun x : E => x) := continuous_id
  simp only [h]
  have h12 : Integrable (fun z : E × E => s z.1 + s z.2) P := h1.add h2
  have h34 : Integrable (fun z : E × E => ⟪f z.1,z.2⟫ + ⟪z.1,f z.2⟫) P := h3.add h4
  rw [integral_add h12 h34,integral_add h1 h2,integral_add h3 h4,
      integral_fun_fst s,integral_fun_snd s,pair_inner μ hf hi,pair_inner μ hi hf,
      Elastic.Covariance.center,inner_zero_left,inner_zero_right,measureReal_restrict_apply_univ,smul_eq_mul]
  ring

variable {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
theorem weighted_cross {v : E → E} (hv : Continuous v) (hz : (∫ x in B, v x ∂μ) = 0) :
    (∫ z : E × E, (1+⟪z.1,z.2⟫) * ⟪v z.1,v z.2⟫ ∂P) =
      ∑ i, ‖∫ x in B, ⟪x,b i⟫ • v x ∂μ‖ ^ 2 := by
  let f := fun i x => ⟪x,b i⟫ • v x
  have hf (i : ι) : Continuous (f i) := (continuous_id.inner continuous_const).smul hv
  have h (z : E × E) : (1+⟪z.1,z.2⟫) * ⟪v z.1,v z.2⟫ =
      ⟪v z.1,v z.2⟫ + ∑ i, ⟪f i z.1,f i z.2⟫ := by
    rw [add_mul,one_mul,← b.sum_inner_mul_inner z.1 z.2, Finset.sum_mul]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    simp only [f,real_inner_smul_left,real_inner_smul_right,mul_assoc,real_inner_comm z.2]
    exact mul_left_comm _ _ _
  have h1 : Integrable (fun z : E × E => ⟪v z.1,v z.2⟫) P :=
    ci2 μ ((hv.comp continuous_fst).inner (hv.comp continuous_snd))
  have h2 (i : ι) : Integrable (fun z : E × E => ⟪f i z.1,f i z.2⟫) P :=
    ci2 μ (((hf i).comp continuous_fst).inner ((hf i).comp continuous_snd))
  simp only [h]
  rw [integral_add h1 (integrable_finsetSum _ fun i _ => h2 i),
    integral_finsetSum _ (fun i _ => h2 i), pair_inner μ hv hv,hz,inner_zero_left,zero_add]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [pair_inner μ (hf i) (hf i),real_inner_self_eq_norm_sq]

theorem weighted_chord {v : E → E} (hv : Continuous v) (hz : (∫ x in B, v x ∂μ) = 0) :
    (∫ z : E × E, (1+⟪z.1,z.2⟫) * ‖v z.1-v z.2‖^2 ∂P) =
      2*mB * (∫ x in B, ‖v x‖ ^ 2 ∂μ) - 2 * ∑ i, ‖∫ x in B, ⟪x,b i⟫ • v x ∂μ‖ ^ 2 := by
  have he (z : E × E) : (1+⟪z.1,z.2⟫) * ‖v z.1-v z.2‖^2 =
      (1+⟪z.1,z.2⟫) * (‖v z.1‖^2 + ‖v z.2‖^2) -
        2 * ((1+⟪z.1,z.2⟫) * ⟪v z.1,v z.2⟫) := by
    rw [norm_sub_sq_real]
    ring
  simp only [he]
  rw [integral_sub,integral_const_mul,weighted_cross μ b hv hz,weighted_mass μ (s := fun x => ‖v x‖ ^ 2) (hv.norm.pow 2)]
  · exact ci2 μ (by fun_prop)
  · exact ci2 μ (by fun_prop)

variable [Nontrivial E]

theorem vector_moment (u : E) :
    (∫ x in B, ⟪x,u⟫ • x ∂μ) = cB • u := by
  apply ext_inner_right ℝ
  intro w
  have h : Continuous (fun x => ⟪x,u⟫ • x) := (continuous_id.inner continuous_const).smul continuous_id
  rw [← right_integral μ h w]
  simp only [real_inner_smul_left,exact_isotropy]

theorem identity_moment :
    (∑ i, ‖∫ x in B, ⟪x,b i⟫ • x ∂μ‖ ^ 2) = nE * cB ^ 2 := by
  simp only [vector_moment,norm_smul,b.orthonormal.1,mul_one,Real.norm_eq_abs,sq_abs,
    Finset.sum_const,Finset.card_univ,nsmul_eq_mul,Module.finrank_eq_card_basis b.toBasis]

omit [Nontrivial E] in
theorem weighted_bound {v : E → E} (hv : Continuous v) :
    (∫ z : E × E, (1+⟪z.1,z.2⟫) * ‖v z.1-v z.2‖ ^ 2 ∂P) -
      (∫ z : E × E, (1+⟪z.1,z.2⟫) * ‖z.1-z.2‖ ^ 2 ∂P) ≤
      2 * ∫ z : E × E, max (‖v z.1-v z.2‖ ^ 2 - ‖z.1-z.2‖ ^ 2) 0 ∂P := by
  have : IsFiniteMeasure U := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  have h1 : Integrable (fun z : E × E => (1+⟪z.1,z.2⟫) * ‖v z.1-v z.2‖ ^ 2) P :=
    ci2 μ (by fun_prop)
  have h2 : Integrable (fun z : E × E => (1+⟪z.1,z.2⟫) * ‖z.1-z.2‖ ^ 2) P :=
    ci2 μ (by fun_prop)
  rw [← integral_sub h1 h2,← integral_const_mul]
  apply integral_mono_ae (h1.sub h2) (ci2 μ (by fun_prop))
  filter_upwards [quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_ball),
    quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_ball)] with z hx hy
  rw [mem_ball,dist_zero_right] at hx hy
  have hp : |⟪z.1,z.2⟫| ≤ 1 := (abs_real_inner_le_norm _ _).trans
    ((mul_le_of_le_one_left (norm_nonneg _) hx.le).trans hy.le)
  have hl : 0 ≤ 1+⟪z.1,z.2⟫ := by linarith only [(abs_le.mp hp).1]
  have hu : 1+⟪z.1,z.2⟫ ≤ 2 := by linarith only [(abs_le.mp hp).2]
  simp only [Pi.sub_apply,← mul_sub]
  exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hl).trans
    (mul_le_mul_of_nonneg_right hu (le_max_right _ _))

theorem gain {v : E → E} {L : ℝ≥0} (hv : LipschitzWith L v)
    (hz : (∫ x in B, v x ∂μ) = 0) {d : ℝ}
    (h₁ : (∫ x in B, ‖x‖ ^ 2 ∂μ) ≤ (∫ x in B, ‖v x‖ ^ 2 ∂μ) + d)
    (h₂ : (∫ z : E × E, max (‖v z.1-v z.2‖ ^ 2 - ‖z.1-z.2‖ ^ 2) 0 ∂P) ≤ d) :
    nE * cB ^ 2 ≤ (∑ i, ‖∫ x in B, ⟪x,b i⟫ • v x ∂μ‖ ^ 2) + (1+mB)*d := by
  have hi : Continuous (fun x : E => x) := continuous_id
  have h := (weighted_bound μ hv.continuous).trans
    (mul_le_mul_of_nonneg_left h₂ (by norm_num))
  rw [weighted_chord μ b hv.continuous hz,weighted_chord μ b hi (Elastic.Covariance.center μ),
    identity_moment μ b] at h
  linarith only [h,mul_le_mul_of_nonneg_left h₁ (show 0 ≤ mB from measureReal_nonneg)]

end Elastic.PairGain
