import ElasticRankLaminate
import Mathlib.MeasureTheory.Measure.Decomposition.RadonNikodym

/-! Projection preserves null sets in the inverse-image direction. -/
noncomputable section
namespace Elastic.Rank
open MeasureTheory Measure Filter Set
open scoped RealInnerProductSpace Topology

theorem fract_meas : Measurable (Int.fract : ℝ → ℝ) := by
  intro s hs
  rw [Int.preimage_fract]
  exact MeasurableSet.iUnion fun z => measurable_id.sub_const _ (hs.inter measurableSet_Ico)

theorem fract_preserving_null :
    QuasiMeasurePreserving (Int.fract : ℝ → ℝ) volume unitMeasure := by
  have hm := fract_meas
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk ?_⟩
  intro s hs hs0
  rw [unitMeasure, ← Measure.restrict_congr_set Ico_ae_eq_Ioc, Measure.restrict_apply hs] at hs0
  rw [Measure.map_apply hm hs, Int.preimage_fract]
  apply measure_iUnion_null
  intro z
  simp only [sub_eq_add_neg]
  exact (measure_preimage_add_right volume (-(z:ℝ)) (s ∩ Ico 0 1)).trans hs0

theorem pulse_reduce (θ : ℝ) (j : ℕ) (t : ℝ) :
    pulse θ (j * Int.fract t) = pulse θ (j*t) := by
  rw [Int.fract, mul_sub, mul_comm (j:ℝ) (⌊t⌋:ℝ)]
  have hp : Function.Periodic (pulse θ) (j:ℝ) := by
    simpa using (pulse_periodic θ).nat_mul j
  exact hp.sub_int_mul_eq _

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
variable (μ : Measure E) [SFinite μ] [μ.IsAddLeftInvariant] {e : E}

theorem height_preserving_null (he : ‖e‖ = 1) :
    QuasiMeasurePreserving (fun x : E => ⟪e,x⟫) μ volume := by
  let H := fun x : E => ⟪e,x⟫
  have hm : Measurable H := (innerSL ℝ e).continuous.measurable
  refine ⟨hm.aemeasurable, Measure.AbsolutelyContinuous.mk ?_⟩
  intro s hs hs0
  let p := fun (x : E) (t : ℝ) => H (t • e + x) ∉ s
  have hm' : MeasurableSet {z : E × ℝ | p z.1 z.2} :=
    hs.compl.preimage (hm.comp (by fun_prop : Measurable fun z : E × ℝ => z.2 • e + z.1))
  have ha : ∀ᵐ x ∂μ, ∀ᵐ t : ℝ, p x t := by
    apply Eventually.of_forall
    intro x
    have hnull : ∀ᵐ t : ℝ, t ∉ s := by
      rw [ae_iff]
      simpa using hs0
    filter_upwards [(measurePreserving_add_right volume (H x)).quasiMeasurePreserving.ae hnull]
      with t ht
    have hid : H (t • e + x) = t + H x := by
      dsimp only [H]
      rw [inner_add_right,real_inner_smul_right,real_inner_self_eq_norm_sq,he]
      ring
    change H (t • e + x) ∉ s
    rw [hid]
    exact ht
  obtain ⟨t,ht⟩ := ((Measure.ae_ae_comm hm').mp ha).exists
  have hz : μ ((fun x : E => t • e + x) ⁻¹' (H ⁻¹' s)) = 0 := by
    have hz := ae_iff.mp ht
    simp only [p,not_not] at hz
    exact hz
  rw [measure_preimage_add] at hz
  rw [Measure.map_apply hm hs]
  exact hz

theorem folded_height_preserving_null (he : ‖e‖ = 1) :
    QuasiMeasurePreserving (fun x : E => Int.fract ⟪e,x⟫) μ unitMeasure :=
  fract_preserving_null.comp (height_preserving_null μ he)

end Elastic.Rank
