import ElasticForward

open MeasureTheory Metric Filter Topology Set Elastic.Sobolev Elastic.Young Elastic.Rank
open scoped ENNReal NNReal ZeroAtInfty
noncomputable section
namespace Elastic.Forward

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {ν : E → Measure (E →L[ℝ] E)} {G : ℕ → E → E →L[ℝ] E} {U : Set E}


/-- Homogeneous gradient laws supported in W, represented by their Bochner
barycentres. No identification with a function-theoretic hull is assumed. -/
def baryHull (p : ℝ≥0∞) (D : Set E) (W : Set (E →L[ℝ] E)) :
    Set (E →L[ℝ] E) :=
  {M | ∃ ρ, HomogeneousGradientYoung p D ρ ∧ lawSupport ρ ⊆ W ∧
    Integrable (fun x => x) ρ ∧ (∫ x, x ∂ρ) = M}

theorem affine_limit (F : E →L[ℝ] E) :
    BoundedGradientLimit (fun _ => F) (Measure.dirac F) := by
  refine ⟨⟨‖F‖,fun _ x y => ?_⟩,⟨‖F‖,fun _ => ?_⟩,?_,?_⟩
  · rw [← map_sub]
    exact F.le_opNorm _
  · filter_upwards with x
    exact ⟨F.differentiableAt,by simp⟩
  · intro φ
    refine ⟨‖φ F‖,fun j => ?_⟩
    simp only [F.fderiv]
    exact ⟨aestronglyMeasurable_const,Eventually.of_forall fun _ => le_rfl⟩
  · intro D φ g _
    simp only [F.fderiv,integral_dirac,integral_const_mul]
    exact tendsto_const_nhds

theorem baryHull_eq {p : ℝ≥0∞} (hp : 1 ≤ p) (ho : IsOpen U) (hu : U.Nonempty)
    {W : Set (E →L[ℝ] E)} (h : PointMassRigidity p U W) : baryHull p U W = W := by
  apply Subset.antisymm
  · rintro F ⟨ρ,hρ,hW,_,he⟩
    obtain ⟨Q,rfl⟩ := h ρ hρ hW
    rw [integral_dirac] at he
    rw [← he]
    apply hW
    simpa [ae_dirac_eq] using support_ae (Measure.dirac Q)
  · intro F hF
    refine ⟨Measure.dirac F,homogeneous_of_limit (affine_limit F) inferInstance ho hu hp,
      ?_,integrable_dirac (by simp),integral_dirac _ _⟩
    intro x hx
    by_cases hh : x = F
    · rwa [hh]
    · have hm := hx ({F}ᶜ) (isOpen_compl_singleton.mem_nhds hh)
      simp at hm

end Elastic.Forward
end
