import ElasticSupport
import ElasticBridge

open MeasureTheory Metric Filter Topology Set Elastic.Sobolev Elastic.Young Elastic.Rank
open scoped ENNReal NNReal ZeroAtInfty
noncomputable section
namespace Elastic.Forward

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {ν : E → Measure (E →L[ℝ] E)} {G : ℕ → E → E →L[ℝ] E} {U : Set E}


theorem local_dirac [IsFiniteMeasure (volume.restrict U)]
    (h : FieldWeakStarTests U G ν) (hp : ∀ᵐ x ∂volume.restrict U, IsProbabilityMeasure (ν x))
    (ig : ∀ j, IntegrableOn (G j) U)
    {V : Set E} (hv : MeasurableSet V) (hsub : V ⊆ U) (s : ℕ → ℕ) (hs : StrictMono s)
    (Q : E →L[ℝ] E)
    (ht : Tendsto (fun j => ∫ x in V, ‖G (s j) x - Q‖) atTop (𝓝 0)) :
    ∀ᵐ x ∂volume.restrict V, ν x = Measure.dirac Q := by
  let _ : IsFiniteMeasure (volume.restrict V) :=
    ⟨(measure_mono (μ := volume.restrict V) (subset_refl univ)).trans_lt
      (lt_of_le_of_lt (Measure.restrict_mono hsub le_rfl univ) (measure_lt_top _ _))⟩
  have prob : ∀ᵐ x ∂volume.restrict V, IsProbabilityMeasure (ν x) :=
    ae_mono (Measure.restrict_mono hsub le_rfl) hp
  have hsupp := tent_compact (isCompact_singleton (x := Q)) (singleton_nonempty Q)
  let φ : C₀(E →L[ℝ] E, ℝ) := ⟨⟨tent {Q},tent_continuous {Q}⟩,
    tendsto_const_nhds.congr'
      ((hasCompactSupport_iff_eventuallyEq.mp hsupp).filter_mono cocompact_le_coclosedCompact).symm⟩
  let g := fun x => ∫ y, tent {Q} y ∂ν x
  have im : IntegrableOn g V :=
    (show IntegrableOn g U volume from (h φ).2.1.integrable (by simp)).mono_set hsub
  have gen := (test_generation h).restrict hv (measure_lt_top _ _).ne
  rw [Measure.restrict_restrict hv,inter_eq_left.mpr hsub] at gen
  have lim := (gen (tent {Q}) (tent_continuous _) hsupp).comp hs.tendsto_atTop
  have lt : Tendsto (fun j => ∫ x in V, tent {Q} (G (s j) x)) atTop
      (𝓝 (∫ _ in V, (1 : ℝ))) := by
    apply tendsto_iff_norm_sub_tendsto_zero.mpr
    apply squeeze_zero (fun _ => norm_nonneg _) _ ht
    intro j
    have iG := (ig (s j)).mono_set hsub
    have it : IntegrableOn (fun x => tent {Q} (G (s j) x)) V :=
      (integrable_const (1:ℝ)).mono'
        ((tent_continuous _).comp_aestronglyMeasurable iG.aestronglyMeasurable)
        (Eventually.of_forall fun _ => tent_norm_le _ _)
    rw [← integral_sub it (integrable_const _)]
    apply (norm_integral_le_integral_norm _).trans
    apply integral_mono (it.sub (integrable_const _)).norm (iG.sub (integrable_const Q)).norm
    intro x
    simp only [Pi.sub_apply,tent,infDist_singleton,dist_eq_norm,sub_right_comm (1:ℝ),
      sub_self, zero_sub,norm_neg,Real.norm_eq_abs]
    rw [abs_of_nonneg (le_min zero_le_one (norm_nonneg _))]
    exact min_le_right .. 
  have eq : (∫ x in V, g x) = ∫ _ in V, (1 : ℝ) := tendsto_nhds_unique lim lt
  have le : ∀ᵐ x ∂volume.restrict V, g x ≤ 1 := by
    filter_upwards [prob] with x hx
    let _ := hx
    simpa [g] using integral_mono (tent_integrable {Q} (ν x)) (integrable_const _) (tent_le {Q})
  have he := (integral_eq_iff_of_ae_le im (integrable_const _) le).mp eq
  filter_upwards [prob,he] with x hx hxe
  let _ := hx
  exact dirac_of_mean_tent_one hxe

end Elastic.Forward
end
