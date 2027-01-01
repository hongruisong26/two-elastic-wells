import ElasticMain
import ElasticExample

open MeasureTheory Elastic.Rank Elastic.Forward Elastic.Single Elastic.Sobolev
open scoped ENNReal
noncomputable section
namespace Elastic.Example

theorem matrix_mem {M U : Mat}
    (h : M.toEuclideanLin.toContinuousLinearMap ∈ orbit U.toEuclideanLin) : M ∈ well U := by
  obtain ⟨Q,hQ,he⟩ := (mem_orbit _ _).mp h
  obtain ⟨R,hR⟩ := Matrix.toEuclideanLin.surjective Q.toLinearMap
  refine ⟨R,(matrix_rotation R).mpr ⟨Q,hQ,hR⟩,Matrix.toEuclideanLin.injective ?_⟩
  rw [euclid_mul,hR]
  exact LinearMap.ext he

/-- The same matrix lies outside every homogeneous gradient barycentre
hull but inside the polyconvex hull. Only the former assertion needs FJM. -/
theorem separating_witness (h : FJM (EuclideanSpace.basisFun (Fin 3) ℝ)) :
    F ∈ polyHull W ∧ F ∉ W ∧
    ∀ p : ℝ≥0∞, 1 ≤ p → F.toEuclideanLin.toContinuousLinearMap ∉
      baryHull p (openCube 3) (wells 1 H) := by
  refine ⟨in_polyHull,outside,?_⟩
  intro p hp
  have eq := (main_from_FJM (by decide : 2 ≤ 3) h Matrix.PosDef.one H_pos
    (Ne.symm H_ne_one) hp (by decide)).2.2.2 rankCondition
  rw [eq]
  intro ha
  exact outside (ha.imp matrix_mem matrix_mem)

end Elastic.Example
end
