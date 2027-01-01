import ElasticSobolevRepresentative
import ElasticYoungLocal
import ElasticSelect

open MeasureTheory Metric Filter Topology Set Elastic.Sobolev Elastic.Young Elastic.Rank
open scoped ENNReal NNReal ZeroAtInfty
noncomputable section
namespace Elastic.Forward

theorem support_ae {Y : Type*} [TopologicalSpace Y] [SecondCountableTopology Y]
    [MeasurableSpace Y] (ρ : Measure Y) : ∀ᵐ y ∂ρ, y ∈ lawSupport ρ := by
  let S := (lawSupport ρ)ᶜ
  by_cases h : S.Nonempty
  · have : Nonempty S := h.to_subtype
    have aux (x : S) : ∃ V : Set Y, IsOpen V ∧ x.val ∈ V ∧ ρ V = 0 := by
      have hn : x.val ∉ lawSupport ρ := x.property
      unfold lawSupport at hn
      simp only [mem_ofPred_eq,not_forall,not_lt] at hn
      obtain ⟨U,hU,hz⟩ := hn
      obtain ⟨V,hv,op,hx⟩ := mem_nhds_iff.mp hU
      exact ⟨V,op,hx,nonpos_iff_eq_zero.mp ((measure_mono hv).trans hz)⟩
    choose V op hx hz using aux
    obtain ⟨s,hs⟩ := (HereditarilyLindelofSpace.isLindelof S).indexed_countable_subcover V op
      (fun y hy => mem_iUnion.mpr ⟨⟨y,hy⟩,hx _⟩)
    exact measure_mono_null hs (measure_iUnion_null (fun n => hz (s n)))
  · exact Eventually.of_forall fun y => by
      by_contra hn
      exact h ⟨y,hn⟩

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {ν : E → Measure (E →L[ℝ] E)} {G : ℕ → E → E →L[ℝ] E} {U : Set E}

theorem test_generation (h : FieldWeakStarTests U G ν) :
    GeneratesC0 (volume.restrict U) G ν := by
  intro φ g hg
  simpa only [mul_comm] using ((h φ).2.2.2.2 g hg).2.2

variable [IsFiniteMeasure (volume.restrict U)]

theorem truncation_limit (h : FieldWeakStarTests U G ν)
    (hp : ∀ᵐ x ∂volume.restrict U, IsProbabilityMeasure (ν x))
    (hg : ∀ j, IntegrableOn (G j) U) {W : Set (E →L[ℝ] E)}
    (hw : IsCompact W) (hn : W.Nonempty)
    (hs : ∀ᵐ x ∂volume.restrict U, lawSupport (ν x) ⊆ W) :
    Tendsto (fun j => ∫ x in U, min 1 (infDist (G j x) W)) atTop (𝓝 0) := by
  have ht := (test_generation h).generates (tent W) (tent_continuous W) (tent_compact hw hn)
  have he : (∫ x in U, (∫ M, tent W M ∂ν x)) = ∫ _ in U, (1 : ℝ) := by
    apply integral_congr_ae
    filter_upwards [hp,hs] with x hx hxs
    let _ := hx
    have hm : tent W =ᵐ[ν x] (fun _ => (1 : ℝ)) :=
      (support_ae (ν x)).mono fun _ hy => tent_one (hxs hy)
    simpa using integral_congr_ae hm
  rw [he] at ht
  have hv := (tendsto_const_nhds (x := ∫ _ in U, (1 : ℝ))).sub ht
  rw [sub_self] at hv
  refine hv.congr' (Eventually.of_forall fun j => ?_)
  have hi : IntegrableOn (fun x => tent W (G j x)) U :=
    (integrable_const (1 : ℝ)).mono'
      ((tent_continuous W).comp_aestronglyMeasurable (hg j).aestronglyMeasurable)
      (Eventually.of_forall fun _ => tent_norm_le _ _)
  change (∫ _ in U, (1 : ℝ)) - (∫ x in U, tent W (G j x)) = _
  rw [← integral_sub (integrable_const _) hi]
  simp [tent]

end Elastic.Forward
end
