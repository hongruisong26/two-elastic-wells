import ElasticHull

open MeasureTheory Metric Filter Topology Set Elastic.Sobolev Elastic.Young Elastic.Rank
open scoped ENNReal NNReal ZeroAtInfty
noncomputable section
namespace Elastic.Forward

open Elastic.Radial
variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ
local notation "V" => EuclideanSpace ℝ (Fin n)
local notation "Iop" => ContinuousLinearMap.id ℝ (V →L[ℝ] V)

/-- The only geometric input used by the forward direction. In this
form both distances and the gradient use the operator norm. -/
def SingleEstimate (n : ℕ) : Prop :=
  let E := EuclideanSpace ℝ (Fin n)
  ∀ L : ℝ≥0, ∃ P γ : ℝ, 0 < P ∧ 0 < γ ∧
    ∀ v : E → E, LipschitzWith L v →
      ∃ (d : E) (Q : E →L[ℝ] E), Q ∈ SO E ∧
        (∫ x in ball (0:E) 1, ‖Q x - (v x - d)‖ ^ 2) ≤
          P * (∫ x in ball (0:E) 1, infDist (fderiv ℝ v x) (SO E)) ^ (1+2*γ) ∧
        (∫ x in ball (0:E) 1, ‖Q - fderiv ℝ v x‖ ^ 2) ≤
          P * (∫ x in ball (0:E) 1, infDist (fderiv ℝ v x) (SO E))

theorem of_single (h : SingleEstimate n) : WeakSingleWell volume Iop := by
  apply weak_of_translated_quadratics volume Iop (fun _ => le_rfl)
  simpa [SingleEstimate,Set.image_id] using h

def rankCondition (A B : Mat) : Prop :=
  ∀ R S : Mat, ProperMatrix R → ProperMatrix S → 1 < (R * A - S * B).rank

def wells (A B : Mat) := orbit A.toEuclideanLin ∪ orbit B.toEuclideanLin

theorem matrix_forward (h2 : 2 ≤ n) (h : WeakSingleWell volume Iop)
    {A B : Mat} (ha : A.PosDef) (hb : B.PosDef) (hs : rankCondition A B)
    (p : ℝ≥0∞) : ConnectedRigidity p (wells A B) := by
  have : NeZero n := ⟨by omega⟩
  exact forward h (matrix_spd ha) (matrix_spd hb) (by simpa using h2)
    ((matrix_separation A B).mp hs) p

/-- Main theorem reduced to two quantitative inequalities on a single
rotation well. The barycentric statement is given in the Young-measure
form; equivalence to other definitions of the hull is a separate result. -/
theorem two_wells (h2 : 2 ≤ n) (h : SingleEstimate n)
    {A B : Mat} (ha : A.PosDef) (hb : B.PosDef) (hne : A ≠ B)
    {p : ℝ≥0∞} (hp : 1 ≤ p) :
    (rankCondition A B ↔ PointMassRigidity p (openCube n) (wells A B)) ∧
    (rankCondition A B ↔ ConnectedRigidity p (wells A B)) ∧
    (rankCondition A B ↔
      sing (B * A⁻¹).toEuclideanLin finrank_euclideanSpace_fin ⟨n-2,by omega⟩ < 1 ∨
      1 < sing (B * A⁻¹).toEuclideanLin finrank_euclideanSpace_fin ⟨1,by omega⟩) ∧
    (rankCondition A B → baryHull p (openCube n) (wells A B) = wells A B) := by
  have fwd (hr : rankCondition A B) := matrix_forward h2 (of_single h) ha hb hr p
  have pm (hr : rankCondition A B) :=
    connected_forces_point_mass (fwd hr) (openCube_open n) (openCube_connected n)
  exact ⟨⟨pm,matrix_converse ha hb hne hp⟩,⟨fwd,matrix_connected_converse ha hb hne hp⟩,
    matrix_test ha B h2,fun hr => baryHull_eq hp (openCube_open n) (openCube_nonempty n) (pm hr)⟩

end Elastic.Forward
end
