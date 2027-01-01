import ElasticConverseLaw

/-! Failure of the strict rank criterion produces a non-Dirac homogeneous law
of ordinary Fréchet gradients of a uniformly Lipschitz sequence. -/
noncomputable section
namespace Elastic.Rank
open MeasureTheory Filter Set
open scoped RealInnerProductSpace Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
variable {θ : ℝ} {e a : E} {A B : E →ₗ[ℝ] E}

def BoundedGradientLimit (f : ℕ → E → E) (ρ : Measure (E →L[ℝ] E)) : Prop :=
  (∃ L : ℝ, ∀ j : ℕ, ∀ x y : E, ‖f j x - f j y‖ ≤ L * ‖x-y‖) ∧
  (∃ C : ℝ, ∀ j : ℕ, ∀ᵐ x : E, DifferentiableAt ℝ (f j) x ∧ ‖fderiv ℝ (f j) x‖ ≤ C) ∧
  (∀ φ : (E →L[ℝ] E) → ℝ, ∃ C : ℝ, ∀ j : ℕ,
    AEStronglyMeasurable (fun x => φ (fderiv ℝ (f j) x)) volume ∧
    ∀ᵐ x : E, ‖φ (fderiv ℝ (f j) x)‖ ≤ C) ∧
  ∀ D : Set E, ∀ φ : (E →L[ℝ] E) → ℝ, ∀ g : E → ℝ, IntegrableOn g D →
    Tendsto (fun j : ℕ => ∫ x in D, φ (fderiv ℝ (f j) x) * g x)
      atTop (𝓝 ((∫ M, φ M ∂ρ) * ∫ x in D, g x))

theorem laminate_limit (h0 : 0 < θ) (h1 : θ < 1) (he : ‖e‖ = 1)
    (F G : E →L[ℝ] E) (hd : ∀ x, F x - G x = ⟪e,x⟫ • a) :
    BoundedGradientLimit (laminate G a e θ) (mixture θ F G) := by
  have hd' (j : ℕ) := laminate_derivative_ae
    (μ := (volume : Measure E)) Measure.AbsolutelyContinuous.rfl he h0 h1 j F G a hd
  refine ⟨⟨‖G‖ + 2*‖a‖,fun j => laminate_lipschitz h0 h1 j G a e he⟩,
    ⟨max ‖F‖ ‖G‖,?_⟩,?_,?_⟩
  · intro j
    filter_upwards [hd' j] with x hx
    refine ⟨hx.differentiableAt,?_⟩
    rw [hx.fderiv]
    split
    · exact le_max_left _ _
    · exact le_max_right _ _
  · intro φ
    refine ⟨max ‖φ F‖ ‖φ G‖,?_⟩
    intro j
    constructor
    · let Y := fun x : E => if Int.fract (j*⟪e,x⟫) < θ then φ F else φ G
      have hm : Measurable Y :=
        Measurable.ite (measurableSet_lt (fract_meas.comp
          (measurable_const.mul (innerSL ℝ e).continuous.measurable)) measurable_const)
          measurable_const measurable_const
      apply hm.aestronglyMeasurable.congr
      filter_upwards [hd' j] with x hx
      rw [hx.fderiv]
      dsimp only [Y]
      split <;> rfl
    · filter_upwards [hd' j] with x hx
      rw [hx.fderiv]
      split
      · exact le_max_left _ _
      · exact le_max_right _ _
  · intro D φ g hg
    rw [integral_mixture h0 h1]
    exact laminate_weak_star (μ := (volume : Measure E)) (ν := volume.restrict D)
      Measure.restrict_le_self.absolutelyContinuous he h0 h1 F G a hd φ hg

theorem converse_witness (ha : SPD A) (hb : SPD B) (hne : A ≠ B) (hs : ¬Separated A B)
    (h0 : 0 < θ) (h1 : θ < 1) :
    ∃ F ∈ orbit A, ∃ G ∈ orbit B, ∃ f : ℕ → E → E,
      IsProbabilityMeasure (mixture θ F G) ∧
      mixture θ F G (orbit A ∪ orbit B)ᶜ = 0 ∧
      (∀ M : E →L[ℝ] E, mixture θ F G ≠ Measure.dirac M) ∧
      BoundedGradientLimit f (mixture θ F G) := by
  obtain ⟨F,hF,G,hG,a,e,_,he,hd⟩ := laminate_witness ha hb hne hs
  have hne' : F ≠ G := by
    intro h
    exact Set.disjoint_left.mp (disjoint_orbits ha hb hne) hF (h.symm ▸ hG)
  exact ⟨F,hF,G,hG,laminate G a e θ,mixture_is_probability h0 h1 F G,
    mixture_outside θ (Or.inl hF) (Or.inr hG),mixture_not_dirac h0 h1 hne',
    laminate_limit h0 h1 he F G hd⟩

section Coordinate
variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

set_option maxHeartbeats 600000 in
theorem matrix_converse_witness {U W : Mat} (hU : U.PosDef) (hW : W.PosDef)
    (hne : U ≠ W) (h2 : 2 ≤ n)
    (hhigh : sing (W * U⁻¹).toEuclideanLin finrank_euclideanSpace_fin ⟨1,by omega⟩ ≤ 1)
    (hlow : 1 ≤ sing (W * U⁻¹).toEuclideanLin finrank_euclideanSpace_fin ⟨n-2,by omega⟩)
    (h0 : 0 < θ) (h1 : θ < 1) :
    ∃ F ∈ orbit U.toEuclideanLin, ∃ G ∈ orbit W.toEuclideanLin, ∃ f : ℕ → V → V,
      IsProbabilityMeasure (mixture θ F G) ∧
      mixture θ F G (orbit U.toEuclideanLin ∪ orbit W.toEuclideanLin)ᶜ = 0 ∧
      (∀ M : V →L[ℝ] V, mixture θ F G ≠ Measure.dirac M) ∧
      BoundedGradientLimit f (mixture θ F G) := by
  apply converse_witness (matrix_spd hU) (matrix_spd hW) (Matrix.toEuclideanLin.injective.ne hne)
    _ h0 h1
  rw [← matrix_separation, matrix_test hU W h2]
  exact not_or.mpr ⟨hlow.not_gt,hhigh.not_gt⟩

end Coordinate

end Elastic.Rank
