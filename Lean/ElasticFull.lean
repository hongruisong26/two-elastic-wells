import ElasticQEnvelope
import ElasticQAffine

open MeasureTheory Metric Set Filter Elastic.Rank Elastic.Forward
open scoped Topology ENNReal NNReal
noncomputable section
namespace Elastic.QC
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
local notation "B" => ball (0:E) 1
local notation "m" => volume.real (ball (0:E) 1)
variable {W : Set (E →L[ℝ] E)}

theorem zero_iff (hw : IsCompact W) (hne : W.Nonempty) (hp : Patch W) (A : E →L[ℝ] E) :
    cell W A ≤ 0 ↔ A ∈ W := by
  constructor
  · intro h
    refine affine hw hne hp A ?_
    intro ε he
    obtain ⟨u,hu,_,hb,hi⟩ := recovery W (continuous_const (y:=A)) he
    refine ⟨u,hu,hb,hi.trans ?_⟩
    rw [setIntegral_const,smul_eq_mul]
    exact add_le_of_nonpos_left (mul_nonpos_of_nonneg_of_nonpos measureReal_nonneg h)
  · intro h
    exact (cell_dist W A).trans ((infDist_le_dist_of_mem h).trans (by simp))

/-- One continuous quasiconvex function separates every matrix outside W. -/
theorem hull_eq (hw : IsCompact W) (hne : W.Nonempty) (hp : Patch W) : hull W = W := by
  apply Subset.antisymm
  · exact fun A h => (zero_iff hw hne hp A).mp
      (h (cell W) (lip W).continuous (cell_qc W) (fun F hf => (zero_iff hw hne hp F).mpr hf))
  · exact fun _ h _ _ _ h₀ => h₀ _ h

variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ
local notation "V" => EuclideanSpace ℝ (Fin n)

theorem two_wells_hull (h2 : 2 ≤ n) {A B' : Mat} (ha : A.PosDef) (hb : B'.PosDef)
    (hr : rankCondition A B') : hull (wells A B') = wells A B' := by
  have : NeZero n := ⟨by omega⟩
  have hs := Elastic.Single.single_well (volume : Measure V) (Elastic.Direct.rotation_energy volume)
  have hA := matrix_spd ha
  have hB := matrix_spd hb
  unfold wells
  apply hull_eq ((compact_orbit _).union (compact_orbit _))
    ((nonempty_orbit _).mono subset_union_left)
  rcases small_phase_after_swap hA hB ((matrix_separation A B').mp hr)
    (by simpa using h2) with hk | hk
  · exact ordered_patch hs hA hB hk
  · rw [union_comm]
    exact ordered_patch hs hB hA hk

end Elastic.QC

namespace Elastic.Verified
open Elastic.Sobolev
variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ

/-- Theorem 1, including the hull with the continuous quasiconvex
sublevel definition and the barycentre formulation, each proved directly. -/
theorem full (h2 : 2 ≤ n) {A B : Mat}
    (ha : A.PosDef) (hb : B.PosDef) (hne : A ≠ B) {p : ℝ≥0∞} (hp : 1 ≤ p) :
    (rankCondition A B ↔ PointMassRigidity p (openCube n) (wells A B)) ∧
    (rankCondition A B ↔ ConnectedRigidity p (wells A B)) ∧
    (rankCondition A B ↔
      sing (B * A⁻¹).toEuclideanLin finrank_euclideanSpace_fin ⟨n-2,by omega⟩ < 1 ∨
      1 < sing (B * A⁻¹).toEuclideanLin finrank_euclideanSpace_fin ⟨1,by omega⟩) ∧
    (rankCondition A B → QC.hull (wells A B) = wells A B) ∧
    (rankCondition A B → baryHull p (openCube n) (wells A B) = wells A B) := by
  obtain ⟨h₁,h₂,h₃,h₄⟩ := main h2 ha hb hne hp h2
  exact ⟨h₁,h₂,h₃, QC.two_wells_hull h2 ha hb,h₄⟩

open Elastic.Example

theorem strict_example :
    F ∈ polyHull W ∧
    F.toEuclideanLin.toContinuousLinearMap ∉ QC.hull (wells 1 H) := by
  refine ⟨in_polyHull,?_⟩
  rw [QC.two_wells_hull (by decide : 2 ≤ 3) Matrix.PosDef.one H_pos Elastic.Example.rankCondition]
  intro h
  exact outside (h.imp matrix_mem matrix_mem)

end Elastic.Verified
end
