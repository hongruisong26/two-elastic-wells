import ElasticSobolevCube

/-! The converse implication in the two-well theorem on the open unit cube.
Here point-mass rigidity is the hypothesis, not an assumption on the laminate. -/
noncomputable section
namespace Elastic.Sobolev
open MeasureTheory Measure Filter Set Metric Elastic.Rank
open scoped NNReal ENNReal Topology ZeroAtInfty

section General
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- One sequence gives the full set of tests and all the Sobolev bounds on
every bounded open domain. The derivative field is the actual derivative. -/
def CommonSequence (f : ℕ → E → E) (ρ : Measure (E →L[ℝ] E)) : Prop :=
  ∀ D : Set E, IsOpen D → Bornology.IsBounded D →
    WeakStarTests D (fun j => fderiv ℝ (f j)) ρ ∧
    ∀ p : ℝ≥0∞, 1 ≤ p → SobolevSequence p D f (fun j => fderiv ℝ (f j))

/-- Assertion (ii) of the two-well statement, with domain and well set explicit. -/
def PointMassRigidity (p : ℝ≥0∞) (D : Set E) (W : Set (E →L[ℝ] E)) : Prop :=
  ∀ ρ : Measure (E →L[ℝ] E), HomogeneousGradientYoung p D ρ →
    lawSupport ρ ⊆ W → ∃ M, ρ = Measure.dirac M

theorem common_of_limit {f : ℕ → E → E} {ρ : Measure (E →L[ℝ] E)}
    (h : BoundedGradientLimit f ρ) (hρ : IsProbabilityMeasure ρ) :
    CommonSequence f ρ :=
  fun _ _ hb => ⟨tests_of_limit h hρ hb, fun p _ => sobolev_family_of_limit h hb p⟩

theorem laminate_all_p {A B : E →ₗ[ℝ] E} (ha : SPD A) (hb : SPD B)
    (hne : A ≠ B) (hs : ¬Separated A B) {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    ∃ F ∈ orbit A, ∃ G ∈ orbit B, ∃ f : ℕ → E → E,
      F ≠ G ∧ IsProbabilityMeasure (mixture θ F G) ∧
      lawSupport (mixture θ F G) = {F,G} ∧
      (∀ M, mixture θ F G ≠ Measure.dirac M) ∧
      CommonSequence f (mixture θ F G) ∧
      ∀ Ω : Set E, IsOpen Ω → Ω.Nonempty → ∀ p : ℝ≥0∞, 1 ≤ p →
        HomogeneousGradientYoung p Ω (mixture θ F G) := by
  obtain ⟨F,hF,G,hG,f,hρ,_,hnd,hlim⟩ := converse_witness ha hb hne hs h0 h1
  have hne' : F ≠ G := by
    intro hf
    exact Set.disjoint_left.mp (disjoint_orbits ha hb hne) hF (hf.symm ▸ hG)
  exact ⟨F,hF,G,hG,f,hne',hρ,lawSupport_mixture h0 h1 F G,hnd,
    common_of_limit hlim hρ,fun _ ho hne _ hp => homogeneous_of_limit hlim hρ ho hne hp⟩

theorem point_mass_forces_separation {A B : E →ₗ[ℝ] E} (ha : SPD A) (hb : SPD B)
    (hne : A ≠ B) {Ω : Set E} (ho : IsOpen Ω) (hΩ : Ω.Nonempty)
    {p : ℝ≥0∞} (hp : 1 ≤ p) (hr : PointMassRigidity p Ω (orbit A ∪ orbit B)) :
    Separated A B := by
  by_contra hs
  obtain ⟨F,hF,G,hG,_,_,_,hsupp,hnd,_,hy⟩ :=
    laminate_all_p ha hb hne hs (θ := 1/2) (by norm_num) (by norm_num)
  have hs' : lawSupport (mixture (1/2) F G) ⊆ orbit A ∪ orbit B := by
    rw [hsupp]
    exact insert_subset (Or.inl hF) (singleton_subset_iff.mpr (Or.inr hG))
  obtain ⟨M,hM⟩ := hr _ (hy Ω ho hΩ p hp) hs'
  exact hnd M hM

end General

section Matrix
variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

set_option maxHeartbeats 600000 in
theorem matrix_sobolev_mixture {U W : Mat} (hU : U.PosDef) (hW : W.PosDef)
    (hne : U ≠ W) (h2 : 2 ≤ n)
    (hhigh : sing (W * U⁻¹).toEuclideanLin finrank_euclideanSpace_fin ⟨1,by omega⟩ ≤ 1)
    (hlow : 1 ≤ sing (W * U⁻¹).toEuclideanLin finrank_euclideanSpace_fin ⟨n-2,by omega⟩)
    {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) :
    ∃ F ∈ orbit U.toEuclideanLin, ∃ G ∈ orbit W.toEuclideanLin, ∃ f : ℕ → V → V,
      IsProbabilityMeasure (mixture θ F G) ∧ lawSupport (mixture θ F G) = {F,G} ∧
      (∀ M, mixture θ F G ≠ Measure.dirac M) ∧
      CommonSequence f (mixture θ F G) ∧
      WeakStarTests (openCube n) (fun j => fderiv ℝ (f j)) (mixture θ F G) ∧
      ∀ p : ℝ≥0∞, 1 ≤ p →
        SobolevSequence p (openCube n) f (fun j => fderiv ℝ (f j)) ∧
        HomogeneousGradientYoung p (openCube n) (mixture θ F G) := by
  obtain ⟨F,hF,G,hG,f,hρ,_,hnd,hl⟩ :=
    matrix_converse_witness hU hW hne h2 hhigh hlow h0 h1
  have hc := common_of_limit hl hρ
  have hD := hc _ (openCube_open n) (openCube_bounded n)
  exact ⟨F,hF,G,hG,f,hρ,lawSupport_mixture h0 h1 F G,hnd,hc,hD.1,
    fun p hp => ⟨hD.2 p hp,
      homogeneous_of_limit hl hρ (openCube_open n) (openCube_nonempty n) hp⟩⟩

/-- The implication (ii) → (i) on the unit cube. In this direction the
dimension lower bound is unnecessary once the two stretches are distinct. -/
theorem matrix_converse {U W : Mat} (hU : U.PosDef) (hW : W.PosDef) (hne : U ≠ W)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hr : PointMassRigidity p (openCube n) (orbit U.toEuclideanLin ∪ orbit W.toEuclideanLin)) :
    ∀ R S : Mat, ProperMatrix R → ProperMatrix S → 1 < (R * U - S * W).rank :=
  (matrix_separation U W).mpr
    (point_mass_forces_separation (matrix_spd hU) (matrix_spd hW)
      (Matrix.toEuclideanLin.injective.ne hne) (openCube_open n) (openCube_nonempty n) hp hr)

theorem matrix_failure {U W : Mat} (hU : U.PosDef) (hW : W.PosDef) (hne : U ≠ W)
    {p : ℝ≥0∞} (hp : 1 ≤ p)
    (hs : ¬(∀ R S : Mat, ProperMatrix R → ProperMatrix S → 1 < (R * U - S * W).rank)) :
    ¬PointMassRigidity p (openCube n) (orbit U.toEuclideanLin ∪ orbit W.toEuclideanLin) :=
  fun hr => hs (matrix_converse hU hW hne hp hr)

end Matrix
end Elastic.Sobolev
