import ElasticVariation
import ElasticUniform

/-! Orthonormal-coordinate formulas for the displacement and the chord.
The sample type Ω is arbitrary, without measure or topology assumptions. -/
noncomputable section
namespace Elastic.Variation
open Elastic.Rank Elastic.Analysis
open scoped RealInnerProductSpace

variable {E ι Ω : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [Fintype ι]

omit [FiniteDimensional ℝ E] in
theorem energy_id (b : OrthonormalBasis ι ℝ E) (X : Ω → E) (x : Ω) :
    energy (fun i p => ⟪b i, X p⟫) x = ‖X x‖ ^ 2 := by
  simpa only [energy, Real.norm_eq_abs, sq_abs] using b.sum_sq_norm_inner_right (X x)

theorem energy_Q (b : OrthonormalBasis ι ℝ E) {Q : E →L[ℝ] E}
    (hQ : Q ∈ SO E) (v : Ω → E) (x : Ω) :
    energy (fun i p => ⟪Q (b i), v p⟫) x = ‖v x‖ ^ 2 := by
  let L : E →ₗᵢ[ℝ] E := ⟨Q.toLinearMap,hQ.2⟩
  exact energy_id (b.map (L.toLinearIsometryEquiv rfl)) v x

omit [FiniteDimensional ℝ E] in
theorem chord_Q (b : OrthonormalBasis ι ℝ E) {Q : E →L[ℝ] E}
    (_hQ : Q ∈ SO E) (v X : Ω → E) (z : Ω × Ω) :
    chord (fun i p => ⟪Q (b i), v p⟫) (fun i p => ⟪b i, X p⟫) z =
      ⟪Q (X z.2 - X z.1), v z.2 - v z.1⟫ := by
  conv_rhs => rw [← b.sum_repr' (X z.2 - X z.1), map_sum, sum_inner]
  unfold chord
  apply Finset.sum_congr rfl
  intro i _
  rw [map_smul, real_inner_smul_left, inner_sub_right, inner_sub_right]
  ring

end Elastic.Variation
