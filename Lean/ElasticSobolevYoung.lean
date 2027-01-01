import ElasticSobolevLp
import ElasticConverse
import Mathlib.Topology.ContinuousMap.ZeroAtInfty

/-! A homogeneous gradient Young measure in the local testing convention.
Every interior ball carries a generating Sobolev sequence, with a uniform Lᵖ
gradient bound and, at p=1, uniform integrability of those gradients.
The witnesses below actually use a single sequence on all such balls. -/
noncomputable section
namespace Elastic.Sobolev
open MeasureTheory Measure Filter Set Metric Elastic.Rank
open scoped NNReal ENNReal Topology ZeroAtInfty
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

def WeakStarTests (D : Set E) (G : ℕ → E → E →L[ℝ] E)
    (ρ : Measure (E →L[ℝ] E)) : Prop :=
  ∀ φ : C₀(E →L[ℝ] E, ℝ), Integrable φ ρ ∧
    (∀ j, MemLp (fun x => φ (G j x)) ∞ (volume.restrict D)) ∧
    (⨆ j, eLpNorm (fun x => φ (G j x)) ∞ (volume.restrict D)) < ∞ ∧
    ∀ g : E → ℝ, IntegrableOn g D →
      (∀ j, IntegrableOn (fun x => φ (G j x) * g x) D) ∧
      Tendsto (fun j => ∫ x in D, φ (G j x) * g x) atTop
        (𝓝 ((∫ M, φ M ∂ρ) * ∫ x in D, g x))

def GeneratedOn (p : ℝ≥0∞) (D : Set E) (ρ : Measure (E →L[ℝ] E)) : Prop :=
  ∃ (f : ℕ → E → E) (G : ℕ → E → E →L[ℝ] E),
    SobolevSequence p D f G ∧ WeakStarTests D G ρ

def HomogeneousGradientYoung (p : ℝ≥0∞) (Ω : Set E) (ρ : Measure (E →L[ℝ] E)) : Prop :=
  1 ≤ p ∧ IsOpen Ω ∧ Ω.Nonempty ∧ IsProbabilityMeasure ρ ∧
    ∀ (x : E) (r : ℝ), 0 < r → closedBall x r ⊆ Ω → GeneratedOn p (ball x r) ρ

variable {f : ℕ → E → E} {ρ : Measure (E →L[ℝ] E)}

theorem lipschitz_family_of_limit (h : BoundedGradientLimit f ρ) :
    ∃ L : ℝ≥0, ∀ j, LipschitzWith L (f j) := by
  obtain ⟨C,hC⟩ := h.1
  refine ⟨C.toNNReal,?_⟩
  intro j
  apply lipschitzWith_iff_norm_sub_le.mpr
  intro x y
  exact (hC j x y).trans
    (mul_le_mul_of_nonneg_right (Real.le_coe_toNNReal _) (norm_nonneg _))

theorem sobolev_family_of_limit (h : BoundedGradientLimit f ρ)
    {D : Set E} (hD : Bornology.IsBounded D) (p : ℝ≥0∞) :
    SobolevSequence p D f (fun j => fderiv ℝ (f j)) := by
  obtain ⟨L,hL⟩ := lipschitz_family_of_limit h
  obtain ⟨_,hd⟩ := h.2.1
  exact family_sobolev hL (fun j => (hd j).mono fun _ hx => hx.1) hD p

theorem tests_of_limit (h : BoundedGradientLimit f ρ) (hρ : IsProbabilityMeasure ρ)
    {D : Set E} (hD : Bornology.IsBounded D) :
    WeakStarTests D (fun j => fderiv ℝ (f j)) ρ := by
  have : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hD.measure_lt_top.ne
  intro φ
  have hφ : Integrable φ ρ := by
    apply memLp_one_iff_integrable.mp
    apply MemLp.of_bound φ.continuous.aestronglyMeasurable ‖φ.toBCF‖
    exact Eventually.of_forall (fun x => φ.toBCF.norm_coe_le_norm x)
  obtain ⟨C,hC⟩ := h.2.2.1 φ
  let Y := fun j x => φ (fderiv ℝ (f j) x)
  have hm (j : ℕ) : AEStronglyMeasurable (Y j) (volume.restrict D) := (hC j).1.restrict
  have hb (j : ℕ) : ∀ᵐ x ∂volume.restrict D, ‖Y j x‖ ≤ C := ae_restrict_of_ae (hC j).2
  have hp (j : ℕ) : MemLp (Y j) ∞ (volume.restrict D) := memLp_top_of_bound (hm j) C (hb j)
  refine ⟨hφ,hp,uniform_norm_bound hm hb ∞,?_⟩
  intro g hg
  exact ⟨fun j => Integrable.mul_of_top_right hg (hp j), h.2.2.2 D φ g hg⟩

theorem generated_of_limit (h : BoundedGradientLimit f ρ) (hρ : IsProbabilityMeasure ρ)
    {D : Set E} (hD : Bornology.IsBounded D) (p : ℝ≥0∞) : GeneratedOn p D ρ :=
  ⟨f, (fun j => fderiv ℝ (f j)), sobolev_family_of_limit h hD p, tests_of_limit h hρ hD⟩

theorem homogeneous_of_limit (h : BoundedGradientLimit f ρ) (hρ : IsProbabilityMeasure ρ)
    {Ω : Set E} (ho : IsOpen Ω) (hne : Ω.Nonempty) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    HomogeneousGradientYoung p Ω ρ :=
  ⟨hp,ho,hne,hρ,fun _ _ _ _ => generated_of_limit h hρ isBounded_ball p⟩

end Elastic.Sobolev
