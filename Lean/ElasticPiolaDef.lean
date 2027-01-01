import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.LinearAlgebra.Matrix.Adjugate

/-! The cofactor in an orthonormal frame, with the derivative directions indexing columns. -/
noncomputable section
namespace Elastic.Piola
open scoped RealInnerProductSpace
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (b : OrthonormalBasis ι ℝ E) (F : E →L[ℝ] E)

def mat : Matrix ι ι ℝ := LinearMap.toMatrix b.toBasis b.toBasis F.toLinearMap

theorem mat_apply (i j : ι) : mat b F i j = ⟪b i, F (b j)⟫ := by
  simp only [mat, LinearMap.toMatrix_apply, b.coe_toBasis_repr_apply, b.repr_apply_apply,
    b.coe_toBasis, ContinuousLinearMap.coe_coe]

variable [FiniteDimensional ℝ E]

def cof : E →L[ℝ] E :=
  (Matrix.toLin b.toBasis b.toBasis (mat b F).adjugate.transpose).toContinuousLinearMap

theorem mat_cof : mat b (cof b F) = (mat b F).adjugate.transpose := by
  unfold mat cof
  exact LinearMap.toMatrix_toLin _ _ _

theorem inner_cof (i j : ι) : ⟪b i, cof b F (b j)⟫ = (mat b F).adjugate j i := by
  rw [← mat_apply, mat_cof, Matrix.transpose_apply]

end Elastic.Piola
