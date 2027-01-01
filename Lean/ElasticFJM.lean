import ElasticAssemble

open MeasureTheory Metric Filter Set Module Elastic.Rank Elastic.Radial
open Elastic.Sobolev Elastic.Forward Elastic.MetricLink
open scoped RealInnerProductSpace Topology ENNReal NNReal
noncomputable section
namespace Elastic.Single
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι]

/-- FJM Theorem 3.1 on the open unit ball, in squared form. The fields
are in W¹² by the distributional definition. In orthonormal coordinates
both norms in this statement are exactly the Frobenius matrix norm.
This proposition is an explicit hypothesis. -/
def FJM (b : OrthonormalBasis ι ℝ E) : Prop :=
  ∃ P : ℝ, 0 < P ∧ ∀ (v : E → E) (G : E → E →L[ℝ] E),
    SobolevOn 2 (ball (0:E) 1) v G →
    ∃ R ∈ SO E, (∫ x in ball (0:E) 1, ‖encode b (R - G x)‖^2) ≤
      P * (∫ x in ball (0:E) 1, infDist (encode b (G x)) (encode b '' SO E) ^ 2)

theorem energy_of_fjm (b : OrthonormalBasis ι ℝ E) (h : FJM b) :
    RotationEnergy (volume : Measure E) := by
  apply rigidity_to_energy volume _ (dominates b)
  obtain ⟨P,hP,h⟩ := h
  refine ⟨P,hP,?_⟩
  intro L v hv
  exact h v (fderiv ℝ v) (sobolev_of_lipschitz hv hv.ae_differentiableAt isBounded_ball 2)

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "Iop" => ContinuousLinearMap.id ℝ (V →L[ℝ] V)

/-- All statements of the criterion with the hull in the barycentric
form. No two-well or compactness estimates are taken as hypotheses. -/
def Criterion (n : ℕ) : Prop :=
  ∀ {A B : Matrix (Fin n) (Fin n) ℝ}, A.PosDef → B.PosDef → A ≠ B →
  ∀ {p : ℝ≥0∞}, 1 ≤ p → ∀ h2 : 2 ≤ n,
    (rankCondition A B ↔ PointMassRigidity p (openCube n) (wells A B)) ∧
    (rankCondition A B ↔ ConnectedRigidity p (wells A B)) ∧
    (rankCondition A B ↔
      sing (B * A⁻¹).toEuclideanLin finrank_euclideanSpace_fin ⟨n-2,by omega⟩ < 1 ∨
      1 < sing (B * A⁻¹).toEuclideanLin finrank_euclideanSpace_fin ⟨1,by omega⟩) ∧
    (rankCondition A B → baryHull p (openCube n) (wells A B) = wells A B)

theorem criterion_of_weak (h : WeakSingleWell volume Iop) : Criterion n := by
  intro A B ha hb hne p hp h2
  have fwd (hr : rankCondition A B) := matrix_forward h2 h ha hb hr p
  have pm (hr : rankCondition A B) :=
    connected_forces_point_mass (fwd hr) (openCube_open n) (openCube_connected n)
  exact ⟨⟨pm,matrix_converse ha hb hne hp⟩,⟨fwd,matrix_connected_converse ha hb hne hp⟩,
    matrix_test ha B h2,fun hr => baryHull_eq hp (openCube_open n) (openCube_nonempty n) (pm hr)⟩

end Elastic.Single
end
