import ElasticTests

open MeasureTheory Metric Filter Set Topology Module
open scoped ENNReal
noncomputable section
namespace Elastic.Cost

/-- A real weak-type bound with a fixed radius cap. It suffices for
the good-set construction, where radii up to two are used. -/
theorem weak_bad_set {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
    {μ : Measure E} [Measure.IsAddHaarMeasure μ] {d : E → ℝ}
    (hi : Integrable d μ) (hp : ∀ᵐ x ∂μ, 0 ≤ d x) (s : Set E) (R : ℝ)
    (bad : ∀ᵐ x ∂μ, x ∈ s → ∃ r : ℝ, 0 < r ∧ r ≤ R ∧
      1 < (⨍ y in ball x r, d y ∂μ)) :
    μ.real s ≤ (4:ℝ)^finrank ℝ E * (∫ x, d x ∂μ) := by
  let ν := μ.withDensity (fun x => ENNReal.ofReal (d x))
  have h : μ s ≤ ENNReal.ofReal ((4:ℝ)^finrank ℝ E) * (1 * ν univ) := by
    apply Elastic.Balls.cover_estimate ν s R
    filter_upwards [bad] with x hx hxs
    obtain ⟨r,hr,hR,hg⟩ := hx hxs
    refine ⟨x,r,hr,hR,mem_ball_self hr,?_⟩
    have hm : 0 < μ.real (ball x r) :=
      ENNReal.toReal_pos (measure_ball_pos _ _ hr).ne' measure_ball_lt_top.ne
    rw [setAverage_eq,smul_eq_mul,← div_eq_inv_mul,lt_div_iff₀ hm,one_mul] at hg
    unfold ν
    rw [one_mul,withDensity_apply _ measurableSet_ball,
      ← ofReal_integral_eq_lintegral_ofReal hi.integrableOn (ae_restrict_of_ae hp)]
    simpa only [measureReal_def, ENNReal.ofReal_toReal measure_ball_lt_top.ne]
      using ENNReal.ofReal_le_ofReal hg.le
  have hν : ν univ = ENNReal.ofReal (∫ x, d x ∂μ) := by
    rw [ofReal_integral_eq_lintegral_ofReal hi hp]
    simp [ν,withDensity_apply]
  rw [one_mul,hν,← ENNReal.ofReal_mul (by positivity : 0 ≤ (4:ℝ)^finrank ℝ E)] at h
  have nn := integral_nonneg_of_ae hp
  have bd := ENNReal.toReal_mono ENNReal.ofReal_ne_top h
  rwa [ENNReal.toReal_ofReal (by positivity)] at bd

/-- The omitted set may change both the label and distance. No strict
inequality between the *new* fraction and distance is used. -/
theorem label_change {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    {S : Set X} (hs : MeasurableSet S) {χ χ' d d' : X → ℝ} {L A : ℝ}
    (hL : 0 ≤ L)
    (ic : Integrable χ μ) (ic' : Integrable χ' μ)
    (id : Integrable d μ) (id' : Integrable d' μ)
    (hc : ∀ᵐ x ∂μ, χ x ∈ Icc (0:ℝ) 1 ∧ χ' x ∈ Icc (0:ℝ) 1)
    (hd : ∀ᵐ x ∂μ, 0 ≤ d x ∧ d' x ≤ L)
    (same : ∀ᵐ x ∂μ, x ∉ S → χ' x = χ x ∧ d' x = d x)
    (size : μ.real S ≤ A*(∫ x, d x ∂μ)) :
    |(∫ x, χ' x ∂μ) - (∫ x, χ x ∂μ)| ≤ A*(∫ x, d x ∂μ) ∧
      (∫ x, d' x ∂μ) ≤ (1+L*A)*(∫ x, d x ∂μ) := by
  have he : |(∫ x, χ' x ∂μ) - (∫ x, χ x ∂μ)| ≤ μ.real S := by
    rw [← integral_sub ic' ic, ← Real.norm_eq_abs]
    apply (norm_integral_le_integral_norm _).trans
    rw [← integral_indicator_one hs]
    apply integral_mono_ae (ic'.sub ic).norm ((integrable_const (1:ℝ)).indicator hs)
    filter_upwards [hc,same] with x hx hx'
    simp only [Pi.sub_apply,Real.norm_eq_abs]
    by_cases h : x ∈ S
    · rw [indicator_of_mem h]
      exact abs_le.mpr ⟨by linarith [hx.1.2,hx.2.1],by linarith [hx.1.1,hx.2.2]⟩
    · rw [indicator_of_notMem h, (hx' h).1,sub_self,abs_zero]
  refine ⟨he.trans size,?_⟩
  have aux : (∫ x, d' x ∂μ) ≤ ∫ x, d x + S.indicator (fun _ => L) x ∂μ := by
    apply integral_mono_ae id' (id.add ((integrable_const L).indicator hs))
    filter_upwards [hd,same] with x hx hx'
    simp only [Pi.add_apply]
    by_cases h : x ∈ S
    · rw [indicator_of_mem h]
      exact hx.2.trans (le_add_of_nonneg_left hx.1)
    · rw [indicator_of_notMem h,(hx' h).2,add_zero]
  rw [integral_add id ((integrable_const L).indicator hs),
    integral_indicator_const L hs, smul_eq_mul] at aux
  linarith only [aux,mul_le_mul_of_nonneg_left size hL]

end Elastic.Cost
end
