import ElasticSobolevMain

/-! The constant-family embedding and assertion (iii) → assertion (ii).
The field definition permits different generating sequences on interior balls. -/
noncomputable section
namespace Elastic.Sobolev
open MeasureTheory Measure Filter Set Metric Elastic.Rank
open scoped NNReal ENNReal Topology ZeroAtInfty

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

def FieldWeakStarTests (D : Set E) (G : ℕ → E → E →L[ℝ] E)
    (ν : E → Measure (E →L[ℝ] E)) : Prop :=
  ∀ φ : C₀(E →L[ℝ] E, ℝ),
    (∀ᵐ x ∂volume.restrict D, Integrable φ (ν x)) ∧
    MemLp (fun x => ∫ M, φ M ∂ν x) ∞ (volume.restrict D) ∧
    (∀ j, MemLp (fun x => φ (G j x)) ∞ (volume.restrict D)) ∧
    (⨆ j, eLpNorm (fun x => φ (G j x)) ∞ (volume.restrict D)) < ∞ ∧
    ∀ g : E → ℝ, IntegrableOn g D →
      (∀ j, IntegrableOn (fun x => φ (G j x) * g x) D) ∧
      IntegrableOn (fun x => (∫ M, φ M ∂ν x) * g x) D ∧
      Tendsto (fun j => ∫ x in D, φ (G j x) * g x) atTop
        (𝓝 (∫ x in D, (∫ M, φ M ∂ν x) * g x))

def GradientYoung (p : ℝ≥0∞) (Ω : Set E) (ν : E → Measure (E →L[ℝ] E)) : Prop :=
  1 ≤ p ∧ IsOpen Ω ∧ Ω.Nonempty ∧
  (∀ᵐ x ∂volume.restrict Ω, IsProbabilityMeasure (ν x)) ∧
  (∀ φ : C₀(E →L[ℝ] E, ℝ),
    AEStronglyMeasurable (fun x => ∫ M, φ M ∂ν x) (volume.restrict Ω)) ∧
  ∀ (x : E) (r : ℝ), 0 < r → closedBall x r ⊆ Ω →
    ∃ (f : ℕ → E → E) (G : ℕ → E → E →L[ℝ] E),
      SobolevSequence p (ball x r) f G ∧ FieldWeakStarTests (ball x r) G ν

/-- Assertion (iii), with the same matrix required on the entire connected domain. -/
def ConnectedRigidity (p : ℝ≥0∞) (W : Set (E →L[ℝ] E)) : Prop :=
  ∀ Ω : Set E, IsOpen Ω → IsConnected Ω → ∀ ν : E → Measure (E →L[ℝ] E),
    GradientYoung p Ω ν → (∀ᵐ x ∂volume.restrict Ω, lawSupport (ν x) ⊆ W) →
    ∃ M ∈ W, ∀ᵐ x ∂volume.restrict Ω, ν x = Measure.dirac M

theorem tests_to_field {D : Set E} {G : ℕ → E → E →L[ℝ] E}
    {ρ : Measure (E →L[ℝ] E)} (h : WeakStarTests D G ρ) :
    FieldWeakStarTests D G (fun _ => ρ) := by
  intro φ
  obtain ⟨hi,hp,hs,ht⟩ := h φ
  refine ⟨Eventually.of_forall (fun _ => hi),memLp_top_const _,hp,hs,?_⟩
  intro g hg
  obtain ⟨hi',ht'⟩ := ht g hg
  refine ⟨hi',Integrable.const_mul hg _,?_⟩
  rw [integral_const_mul]
  exact ht'

theorem homogeneous_to_field {p : ℝ≥0∞} {Ω : Set E} {ρ : Measure (E →L[ℝ] E)}
    (h : HomogeneousGradientYoung p Ω ρ) : GradientYoung p Ω (fun _ => ρ) := by
  obtain ⟨hp,ho,hne,hρ,hg⟩ := h
  refine ⟨hp,ho,hne,Eventually.of_forall (fun _ => hρ),fun _ => aestronglyMeasurable_const,?_⟩
  intro x r hr hs
  obtain ⟨f,G,hf,hG⟩ := hg x r hr hs
  exact ⟨f,G,hf,tests_to_field hG⟩

theorem constant_dirac_of_ae {Ω : Set E} (ho : IsOpen Ω) (hne : Ω.Nonempty)
    {ρ : Measure (E →L[ℝ] E)} {M : E →L[ℝ] E}
    (h : ∀ᵐ _x ∂volume.restrict Ω, ρ = Measure.dirac M) : ρ = Measure.dirac M := by
  have : NeZero (volume Ω) := ⟨(ho.measure_pos volume hne).ne'⟩
  exact h.exists.choose_spec

theorem connected_forces_point_mass {p : ℝ≥0∞} {W : Set (E →L[ℝ] E)}
    (h : ConnectedRigidity p W) {Ω : Set E} (ho : IsOpen Ω) (hc : IsConnected Ω) :
    PointMassRigidity p Ω W := by
  intro ρ hρ hs
  obtain ⟨M,_,he⟩ := h Ω ho hc _ (homogeneous_to_field hρ) (Eventually.of_forall (fun _ => hs))
  exact ⟨M,constant_dirac_of_ae ho hc.nonempty he⟩

theorem matrix_connected_converse {n : ℕ} {U W : Matrix (Fin n) (Fin n) ℝ}
    (hU : U.PosDef) (hW : W.PosDef) (hne : U ≠ W) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (h : ConnectedRigidity p (orbit U.toEuclideanLin ∪ orbit W.toEuclideanLin)) :
    ∀ R S : Matrix (Fin n) (Fin n) ℝ, ProperMatrix R → ProperMatrix S →
      1 < (R * U - S * W).rank :=
  matrix_converse hU hW hne hp
    (connected_forces_point_mass h (openCube_open n) (openCube_connected n))

end Elastic.Sobolev
