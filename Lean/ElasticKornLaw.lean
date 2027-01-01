import ElasticKornPairs
import ElasticCov
import ElasticUniform

open MeasureTheory Metric Filter Set Module Elastic.Rank Elastic.Good Elastic.Radial Elastic.Analysis
open scoped RealInnerProductSpace Topology ENNReal NNReal
noncomputable section
namespace Elastic.Korn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]

local notation "B" => ball (0:E) 1
local notation "W" => closedBall (0:E) 1
local notation "X" => (Subtype.val : Subtype (fun x : E => x ∈ closedBall (0:E) 1) → E)

local notation "m" => μ.real (ball (0:E) 1)
local notation "U" => μ.restrict (ball (0:E) 1)

variable (μ) in
theorem law :
    ∃ ν : Measure (Subtype (fun x : E => x ∈ closedBall (0:E) 1)), IsProbabilityMeasure ν ∧
      ν.map X = (μ B)⁻¹ • U := by
  let ν := (μ B)⁻¹ • (U).comap X
  have hx : Measurable X := continuous_subtype_val.measurable
  have hmap : ν.map X = (μ B)⁻¹ • U := by
    unfold ν
    rw [Measure.map_smul _ hx.aemeasurable,
      (MeasurableEmbedding.subtype_coe measurableSet_closedBall).map_comap,
      Subtype.range_val,Measure.restrict_restrict measurableSet_closedBall, inter_eq_right.mpr ball_subset_closedBall]
  refine ⟨ν,⟨?_⟩,hmap⟩
  rw [← preimage_univ (f := X), ← Measure.map_apply hx MeasurableSet.univ, hmap,
    smul_apply,Measure.restrict_apply_univ,smul_eq_mul]
  exact ENNReal.inv_mul_cancel (measure_ball_pos μ _ zero_lt_one).ne' measure_ball_lt_top.ne

variable {ν : Measure (Subtype (fun x : E => x ∈ closedBall (0:E) 1))} [IsProbabilityMeasure ν]



omit [Measure.IsAddHaarMeasure μ] [IsProbabilityMeasure ν] in
theorem pull (hl : ν.map X = (μ B)⁻¹ • U) {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : E → Y} (hf : Continuous f) :
    (∫ p, f (X p) ∂ν) = m⁻¹ • (∫ x in B, f x ∂μ) := by
  rw [← integral_map continuous_subtype_val.measurable.aemeasurable hf.aestronglyMeasurable,
    hl,integral_smul_measure,ENNReal.toReal_inv]
  rfl

theorem pullPair (hl : ν.map X = (μ B)⁻¹ • U) {f : E × E → ℝ} (hf : Continuous f) :
    (∫ z, f (X z.1,X z.2) ∂ν.prod ν) =
      m⁻¹ * (m⁻¹ * ∫ z, f z ∂(U).prod U) := by
  let _ : IsFiniteMeasure U := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have hx : Measurable X := continuous_subtype_val.measurable
  change (∫ z, f (Prod.map X X z) ∂ν.prod ν) = _
  rw [← integral_map (hx.prodMap hx).aemeasurable hf.aestronglyMeasurable,
      ← Measure.map_prod_map ν ν hx hx,hl,Measure.prod_smul_left,Measure.prod_smul_right,
      integral_smul_measure,integral_smul_measure,ENNReal.toReal_inv,smul_eq_mul,smul_eq_mul]
  rfl


omit [IsProbabilityMeasure ν] in
theorem lower (hl : ν.map X = (μ B)⁻¹ • U) [Nontrivial E] (p : ↥W) (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (1/2 : ℝ) ^ finrank ℝ E * r ^ finrank ℝ E ≤ ν.real (ball p r) := by
  have he : ball p r = X ⁻¹' ball (X p) r := by ext x; rfl
  have hp : ‖X p‖ ≤ 1 := by simpa only [mem_closedBall,dist_zero_right] using p.property
  have h := intersection_volume μ hp hr (by linarith)
  rw [he,measureReal_def,← Measure.map_apply continuous_subtype_val.measurable
    measurableSet_ball,hl,smul_apply,Measure.restrict_apply measurableSet_ball,
    smul_eq_mul,ENNReal.toReal_mul,ENNReal.toReal_inv]
  change _ ≤ m⁻¹ * μ.real (ball (X p) r ∩ B)
  rw [le_inv_mul_iff₀ (mass μ),mul_comm,← mul_pow, show (1/2:ℝ)*r=r/2 by ring]
  exact h

/-- The diameter estimate for a centred vector field. -/
theorem centred_diameter {Ω E : Type*} [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
    {ν : Measure Ω} [IsProbabilityMeasure ν] {Y : Ω → E} {v : E → E} {K : ℝ≥0} (hv : LipschitzWith K v)
    (hx : Continuous Y) (hb : ∀ p, ‖Y p‖ ≤ 1) (mv : (∫ p, v (Y p) ∂ν) = 0) (p : Ω) :
    ‖v (Y p)‖ ≤ 2 * (K : ℝ) := by
  have hi : Integrable (fun x => v (Y x)) ν :=
    (hv.continuous.comp hx).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : (∫ x, v (Y p) - v (Y x) ∂ν) = v (Y p) := by
    rw [integral_sub (integrable_const _) hi, mv]
    simp
  have h' := norm_integral_le_integral_norm (μ := ν) (fun x => v (Y p) - v (Y x))
  rw [he] at h'
  refine h'.trans ?_
  calc
    _ ≤ ∫ _ : Ω, 2 * (K : ℝ) ∂ν := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (integrable_const _)
      filter_upwards with x
      exact (hv.norm_sub_le _ _).trans ((mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (show ‖Y p‖ + ‖Y x‖ ≤ 2 by linarith [hb p, hb x]))
          K.coe_nonneg).trans_eq (mul_comm _ _))
    _ = _ := by simp

end Elastic.Korn
