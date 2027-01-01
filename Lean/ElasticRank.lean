import Mathlib.Analysis.InnerProductSpace.Spectrum
import Mathlib.Analysis.InnerProductSpace.Projection.FiniteDimensional
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Geometry of the two-well test, part 1. All rotations have determinant +1.
The hypotheses here do not require positive definiteness, or even injectivity of H. -/
noncomputable section
namespace Elastic.Rank
open Module Submodule
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def IsProper (Q : E ≃ₗᵢ[ℝ] E) : Prop := LinearMap.det Q.toLinearMap = 1

def Linked (H : E →ₗ[ℝ] E) : Prop :=
  ∃ R S : E ≃ₗᵢ[ℝ] E, IsProper R ∧ IsProper S ∧
    finrank ℝ (R.toLinearMap - S.toLinearMap.comp H).range ≤ 1

def IsoHyperplane (H : E →ₗ[ℝ] E) : Prop :=
  ∃ P : Submodule ℝ E, finrank ℝ P + 1 = finrank ℝ E ∧ ∀ x ∈ P, ‖H x‖ = ‖x‖

def DefinitePlane (H : E →ₗ[ℝ] E) : Prop :=
  ∃ P : Submodule ℝ E, finrank ℝ P = 2 ∧
    ((∀ x ∈ P, x ≠ 0 → ‖H x‖ < ‖x‖) ∨ (∀ x ∈ P, x ≠ 0 → ‖x‖ < ‖H x‖))

theorem proper_extend (H : E →ₗ[ℝ] E) (P : Submodule ℝ E)
    (hp : finrank ℝ P + 1 = finrank ℝ E) (h : ∀ x ∈ P, ‖H x‖ = ‖x‖) :
    ∃ R : E ≃ₗᵢ[ℝ] E, IsProper R ∧ ∀ x ∈ P, R x = H x := by
  let L : P →ₗᵢ[ℝ] E := ⟨H.domRestrict P, fun x => h x x.property⟩
  let Q := L.extend.toLinearIsometryEquiv rfl
  have hQ : ∀ x ∈ P, Q x = H x := fun x hx => L.extend_apply ⟨x,hx⟩
  let b := stdOrthonormalBasis ℝ E
  have hdet := b.det_to_matrix_orthonormalBasis_real (b.map Q)
  have hd : b.toBasis.det (b.map Q) = LinearMap.det Q.toLinearMap := by
    change b.toBasis.det (Q.toLinearMap ∘ b.toBasis) = _
    rw [Basis.det_comp, Basis.det_self, mul_one]
  rw [hd] at hdet
  rcases hdet with hpos | hneg
  · exact ⟨Q, hpos, hQ⟩
  · refine ⟨P.reflection.trans Q, ?_, ?_⟩
    · have hr : finrank ℝ Pᗮ = 1 := by
        have := P.finrank_add_finrank_orthogonal
        omega
      change LinearMap.det (Q.toLinearMap.comp P.reflection.toLinearMap) = 1
      rw [LinearMap.det_comp, hneg, P.det_reflection, hr]
      norm_num
    · intro x hx
      change Q (P.reflection x) = _
      rw [reflection_mem_subspace_eq_self hx, hQ x hx]

theorem shrink_to_hyperplane (hE : 0 < finrank ℝ E) (P : Submodule ℝ E)
    (h : finrank ℝ E ≤ finrank ℝ P + 1) :
    ∃ K : Submodule ℝ E, finrank ℝ K + 1 = finrank ℝ E ∧ K ≤ P := by
  by_cases hp : P = ⊤
  · subst P
    obtain ⟨x,hx⟩ := finrank_pos_iff_exists_ne_zero.mp hE
    refine ⟨(ℝ ∙ x)ᗮ, ?_, le_top⟩
    have he := (ℝ ∙ x).finrank_add_finrank_orthogonal
    rw [finrank_span_singleton hx] at he
    omega
  · have := P.finrank_lt hp
    exact ⟨P, by omega, le_rfl⟩

theorem linked_iff_hyperplane (H : E →ₗ[ℝ] E) (hE : 0 < finrank ℝ E) :
    Linked H ↔ IsoHyperplane H := by
  constructor
  · rintro ⟨R,S,_,_,hr⟩
    let A := R.toLinearMap - S.toLinearMap.comp H
    change finrank ℝ A.range ≤ 1 at hr
    have he := A.finrank_range_add_finrank_ker
    obtain ⟨K,hK,hsub⟩ := shrink_to_hyperplane hE A.ker (by omega)
    refine ⟨K,hK,?_⟩
    intro x hx
    have hz : R x - S (H x) = 0 := LinearMap.mem_ker.mp (hsub hx)
    simpa using congrArg norm (sub_eq_zero.mp hz).symm
  · rintro ⟨P,hp,h⟩
    obtain ⟨R,hR,hx⟩ := proper_extend H P hp h
    refine ⟨R, LinearIsometryEquiv.refl ℝ E, hR, ?_, ?_⟩
    · change LinearMap.det (LinearMap.id : E →ₗ[ℝ] E) = 1
      simp
    · let A := R.toLinearMap - H
      change finrank ℝ A.range ≤ 1
      have he := A.finrank_range_add_finrank_ker
      have hs : P ≤ A.ker := fun x hpx => LinearMap.mem_ker.mpr (sub_eq_zero.mpr (hx x hpx))
      have := Submodule.finrank_mono hs
      omega

theorem definite_excludes_hyperplane (H : E →ₗ[ℝ] E) :
    DefinitePlane H → ¬ IsoHyperplane H := by
  rintro ⟨V,hv,h⟩ ⟨P,hp,hiso⟩
  have hi : V ⊓ P ≠ ⊥ := by
    intro hz
    have hdim := V.finrank_sup_add_finrank_inf_eq P
    rw [hz, finrank_bot] at hdim
    have := (V ⊔ P).finrank_le
    omega
  obtain ⟨x,⟨hx,hx'⟩,hne⟩ := exists_mem_ne_zero_of_ne_bot hi
  rcases h with h | h
  · exact (h x hx hne).ne (hiso x hx')
  · exact (h x hx hne).ne (hiso x hx').symm

end Elastic.Rank
