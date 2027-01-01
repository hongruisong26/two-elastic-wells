import ElasticRankTensor
import Mathlib.Analysis.Matrix.Hermitian
import Mathlib.LinearAlgebra.Matrix.PosDef
import Mathlib.LinearAlgebra.Matrix.Rank

/-! Coordinate form. The relative stretch is the literal matrix product B * A⁻¹. -/
noncomputable section
namespace Elastic.Rank
open Module Matrix
open scoped RealInnerProductSpace
variable {n : ℕ}
local notation "Mat" => Matrix (Fin n) (Fin n) ℝ
local notation "V" => EuclideanSpace ℝ (Fin n)

theorem matrix_spd {A : Mat} (ha : A.PosDef) : SPD A.toEuclideanLin := by
  refine ⟨Matrix.isSymmetric_toEuclideanLin_iff.mpr ha.1, ?_⟩
  intro x hx
  have hz : x.ofLp ≠ 0 := by
    intro h
    apply hx
    ext i
    exact congrFun h i
  have hp := ha.dotProduct_mulVec_pos hz
  rw [EuclideanSpace.inner_eq_star_dotProduct, star_trivial]
  rw [star_trivial] at hp
  exact hp

theorem euclid_mul (A B : Mat) : (A * B).toEuclideanLin =
    A.toEuclideanLin.comp B.toEuclideanLin := Matrix.toLpLin_mul 2 2 2 A B

theorem euclid_one : (1 : Mat).toEuclideanLin = LinearMap.id := Matrix.toLpLin_one 2

theorem euclid_det (A : Mat) : LinearMap.det A.toEuclideanLin = A.det := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal, LinearMap.det_toLin]

theorem euclid_rank (A : Mat) : A.rank = finrank ℝ A.toEuclideanLin.range := by
  rw [Matrix.toEuclideanLin_eq_toLin_orthonormal]
  exact A.rank_eq_finrank_range_toLin _ _

theorem matrix_relative {A : Mat} (ha : A.PosDef) (B : Mat) :
    relative (matrix_spd ha) B.toEuclideanLin = (B * A⁻¹).toEuclideanLin := by
  have hi : IsUnit A.det := (Matrix.isUnit_iff_isUnit_det A).mp ha.isUnit
  ext y : 1
  obtain ⟨x,rfl⟩ := (matrix_spd ha).equiv.surjective y
  change B.toEuclideanLin ((matrix_spd ha).equiv.symm ((matrix_spd ha).equiv x)) =
    (B * A⁻¹).toEuclideanLin (A.toEuclideanLin x)
  rw [LinearEquiv.symm_apply_apply, ← LinearMap.comp_apply, ← euclid_mul, mul_assoc,
    Matrix.nonsing_inv_mul _ hi, mul_one]

def ProperMatrix (Q : Mat) : Prop := Q.transpose * Q = 1 ∧ Q.det = 1

theorem matrix_rotation (Q : Mat) :
    ProperMatrix Q ↔ ∃ R : V ≃ₗᵢ[ℝ] V, IsProper R ∧ Q.toEuclideanLin = R.toLinearMap := by
  have hh : Q.transpose * Q = 1 ↔
      (LinearMap.adjoint Q.toEuclideanLin).comp Q.toEuclideanLin = LinearMap.id := by
    rw [← Matrix.toEuclideanLin_conjTranspose_eq_adjoint,
      Matrix.conjTranspose_eq_transpose_of_trivial, ← euclid_mul, ← euclid_one]
    exact Matrix.toEuclideanLin.injective.eq_iff.symm
  rw [ProperMatrix, hh, ← euclid_det]
  constructor
  · rintro ⟨h,hdet⟩
    have hp (x y : V) : ⟪Q.toEuclideanLin x, Q.toEuclideanLin y⟫ = ⟪x,y⟫ := by
      rw [← LinearMap.adjoint_inner_left, ← LinearMap.comp_apply, h, LinearMap.id_apply]
    exact ⟨(Q.toEuclideanLin.isometryOfInner hp).toLinearIsometryEquiv rfl, hdet, rfl⟩
  · rintro ⟨R,hR,he⟩
    rw [he]
    refine ⟨?_,hR⟩
    ext x : 1
    refine ext_inner_right ℝ ?_
    intro y
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left]
    exact R.inner_map_map x y

theorem matrix_difference_rank (R S A B : Mat) (U W : V ≃ₗᵢ[ℝ] V)
    (hR : R.toEuclideanLin = U.toLinearMap) (hS : S.toEuclideanLin = W.toLinearMap) :
    (R * A - S * B).rank = finrank ℝ (diff A.toEuclideanLin B.toEuclideanLin U W).range := by
  rw [euclid_rank, map_sub, euclid_mul, euclid_mul, hR, hS]
  rfl

theorem matrix_separation (A B : Mat) :
    (∀ R S : Mat, ProperMatrix R → ProperMatrix S → 1 < (R * A - S * B).rank) ↔
      Separated A.toEuclideanLin B.toEuclideanLin := by
  constructor
  · intro h U W hU hW
    obtain ⟨R,hR⟩ := Matrix.toEuclideanLin.surjective U.toLinearMap
    obtain ⟨S,hS⟩ := Matrix.toEuclideanLin.surjective W.toLinearMap
    rw [← matrix_difference_rank R S A B U W hR hS]
    exact h R S ((matrix_rotation R).mpr ⟨U,hU,hR⟩) ((matrix_rotation S).mpr ⟨W,hW,hS⟩)
  · intro h R S hR hS
    obtain ⟨U,hU,he⟩ := (matrix_rotation R).mp hR
    obtain ⟨W,hW,hf⟩ := (matrix_rotation S).mp hS
    rw [matrix_difference_rank R S A B U W he hf]
    exact h U W hU hW

theorem matrix_test {A : Mat} (ha : A.PosDef) (B : Mat) (h2 : 2 ≤ n) :
    (∀ R S : Mat, ProperMatrix R → ProperMatrix S → 1 < (R * A - S * B).rank) ↔
      sing (B * A⁻¹).toEuclideanLin finrank_euclideanSpace_fin ⟨n-2, by omega⟩ < 1 ∨
      1 < sing (B * A⁻¹).toEuclideanLin finrank_euclideanSpace_fin ⟨1, by omega⟩ := by
  rw [matrix_separation, two_wells (matrix_spd ha) _ finrank_euclideanSpace_fin h2,
      matrix_relative ha]
  rfl

theorem matrix_exact_link {A B : Mat} (ha : A.PosDef) (hb : B.PosDef) (hne : A ≠ B)
    (h2 : 2 ≤ n) :
    (∃ R S : Mat, ProperMatrix R ∧ ProperMatrix S ∧ (R * A - S * B).rank = 1) ↔
      sing (B * A⁻¹).toEuclideanLin finrank_euclideanSpace_fin ⟨1, by omega⟩ ≤ 1 ∧
      1 ≤ sing (B * A⁻¹).toEuclideanLin finrank_euclideanSpace_fin ⟨n-2, by omega⟩ := by
  rw [← matrix_relative ha,
    ← exact_rank_one (matrix_spd ha) (matrix_spd hb)
       (Matrix.toEuclideanLin.injective.ne hne) finrank_euclideanSpace_fin h2]
  constructor
  · rintro ⟨R,S,hR,hS,h⟩
    obtain ⟨U,hU,he⟩ := (matrix_rotation R).mp hR
    obtain ⟨W,hW,hf⟩ := (matrix_rotation S).mp hS
    rw [matrix_difference_rank R S A B U W he hf] at h
    exact ⟨U,W,hU,hW,h⟩
  · rintro ⟨U,W,hU,hW,h⟩
    obtain ⟨R,hR⟩ := Matrix.toEuclideanLin.surjective U.toLinearMap
    obtain ⟨S,hS⟩ := Matrix.toEuclideanLin.surjective W.toLinearMap
    exact ⟨R,S, (matrix_rotation R).mpr ⟨U,hU,hR⟩, (matrix_rotation S).mpr ⟨W,hW,hS⟩,
      (matrix_difference_rank R S A B U W hR hS).trans h⟩

end Elastic.Rank
