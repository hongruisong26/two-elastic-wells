import ElasticThin
import ElasticYoungLocal

/-! Weighted generation on the endpoint strip, using eventual pointwise stabilization. -/
noncomputable section
namespace Elastic.Endpoint
open MeasureTheory Filter Topology Set
open scoped ZeroAtInfty

/-- No bound on the gradients themselves and no finiteness of the base measure are needed. -/
theorem generates_of_eventually_eq {X Y : Type*} [MeasurableSpace X]
    [MetricSpace Y] [MeasurableSpace Y] [MeasurableSingletonClass Y]
    {μ : Measure X} {G : ℕ → X → Y} {F : X → Y}
    (hm : ∀ j, AEStronglyMeasurable (G j) μ)
    (ha : ∀ᵐ x ∂μ, ∀ᶠ j in atTop, G j x = F x) :
    Young.GeneratesC0 μ G (fun x => Measure.dirac (F x)) := by
  intro φ w hw
  simp only [integral_dirac]
  apply tendsto_integral_of_dominated_convergence (fun x => ‖w x‖ * ‖φ.toBCF‖)
  · exact fun j => hw.aestronglyMeasurable.mul (φ.continuous.comp_aestronglyMeasurable (hm j))
  · exact hw.norm.mul_const _
  · intro j
    refine Eventually.of_forall fun x => ?_
    rw [norm_mul]
    exact mul_le_mul_of_nonneg_left (φ.toBCF.norm_coe_le_norm _) (norm_nonneg _)
  · filter_upwards [ha] with x hx
    apply tendsto_const_nhds.congr'
    filter_upwards [hx] with j hj
    rw [hj]

/-- The actual thin-layer gradients generate the nonhomogeneous two-sided Dirac field
for all C₀ tests against all L¹ weights on the strip. -/
theorem thin_layer_tests (n : ℕ) :
    let X := Fin (n+2) → ℝ
    let u := fun j : ℕ => (layer Real.smoothTransition ((j:ℝ)+1) : X → X)
    let G := fun j : ℕ => fderiv ℝ (u j)
    Young.GeneratesC0 (volume.restrict (strip n 1)) G
      (fun x => Measure.dirac (if x 0 < 0 then ContinuousLinearMap.id ℝ X
        else (1/2:ℝ) • ContinuousLinearMap.id ℝ X)) := by
  obtain ⟨_,⟨_,_,hb⟩,ha,_⟩ := thin_layer n
  exact generates_of_eventually_eq (fun j => (hb j).2.1.aestronglyMeasurable)
    (ae_restrict_of_ae ha)

/-- Both labels occur on sets of positive volume, so this limit is not homogeneous. -/
theorem thin_layer_nonconstant (n : ℕ) :
    let X := Fin (n+2) → ℝ
    ¬ ∃ ρ : Measure (X →L[ℝ] X), ∀ᵐ x ∂volume.restrict (strip n 1),
      Measure.dirac (if x 0 < 0 then ContinuousLinearMap.id ℝ X
        else (1/2:ℝ) • ContinuousLinearMap.id ℝ X) = ρ := by
  intro X
  rintro ⟨ρ,hρ⟩
  have ho : IsOpen (strip n 1) := by
    apply isOpen_set_pi (finite_univ)
    intro i _
    cases i using Fin.cases <;> simp only [Fin.cons_zero,Fin.cons_succ] <;> exact isOpen_Ioo
  have obtain_eq (S : Set X) (hs : IsOpen S) (hn : (strip n 1 ∩ S).Nonempty) :
      ∃ x ∈ S, Measure.dirac (if x 0 < 0 then ContinuousLinearMap.id ℝ X
        else (1/2:ℝ) • ContinuousLinearMap.id ℝ X) = ρ := by
    have : NeZero (volume (strip n 1 ∩ S)) := ⟨((ho.inter hs).measure_pos volume hn).ne'⟩
    obtain ⟨x,hx,he⟩ := ((ae_restrict_mem (μ := volume) (ho.inter hs).measurableSet).and
      (ae_mono (Measure.restrict_mono inter_subset_left le_rfl) hρ)).exists
    exact ⟨x,hx.2,he⟩
  obtain ⟨x,hx,hxl⟩ := obtain_eq {x | x 0 < 0}
    (isOpen_lt (continuous_apply _) continuous_const)
    ⟨fun _ => -1/2, by rw [strip_mem]; norm_num, by change (-1:ℝ)/2 < 0; norm_num⟩
  obtain ⟨y,hy,hyr⟩ := obtain_eq {x | 0 < x 0}
    (isOpen_lt continuous_const (continuous_apply _))
    ⟨fun _ => 1/2, by rw [strip_mem]; norm_num, by change 0 < (1:ℝ)/2; norm_num⟩
  change x 0 < 0 at hx
  change 0 < y 0 at hy
  rw [ite_eq_left hx] at hxl
  rw [ite_eq_right (not_lt.mpr (le_of_lt hy))] at hyr
  have ht := congrArg (fun μ : Measure (X →L[ℝ] X) => ∫ T, T (fun _ => 1) 0 ∂μ)
    (hxl.trans hyr.symm)
  norm_num [X, integral_dirac, smul_apply] at ht

end Elastic.Endpoint
end