import ElasticPair

open MeasureTheory Filter Set Metric Topology Module Elastic.Radial
open scoped RealInnerProductSpace NNReal ENNReal
noncomputable section
namespace Elastic.RadialTest

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [Fintype ι] (b : OrthonormalBasis ι ℝ E)
local notation "N" => (finrank ℝ E : ℝ)

theorem sum_direction (D : E →L[ℝ] ℝ) (x : E) :
    (∑ j, ⟪b j,x⟫ * D (b j)) = D x := by
  simpa only [map_sum,map_smul,smul_eq_mul] using congrArg D (b.sum_repr' x)

/-- Summing minors with one linear coordinate in each term eliminates
    all mixed directions except the fixed direction e. -/
theorem sum_det (u : E → ℝ) (e x : E) :
    (∑ j, weight 1 x * det (innerSL ℝ (b j)) u e (b j) x) =
      weight 1 x * (fderiv ℝ u x e - N * fderiv ℝ u x e) := by
  have hd (j : ι) : det (innerSL ℝ (b j)) u e (b j) x =
      ⟪b j,e⟫ * fderiv ℝ u x (b j) - fderiv ℝ u x e := by
    unfold det
    rw [(innerSL ℝ (b j)).hasFDerivAt.fderiv]
    simp [b.orthonormal.1]
  simp only [hd,← Finset.mul_sum]
  rw [Finset.sum_sub_distrib,sum_direction b,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul,finrank_eq_card_basis b.toBasis]

/-- The corresponding sum of angular derivatives produces the full
    radial direction, without a boundary trace or a smooth approximation. -/
theorem sum_spin (u : E → ℝ) (e x : E) :
    (∑ j, edge 1 x * innerSL ℝ (b j) x * spin u e (b j) x) =
      2 * ⟪x,e⟫ * fderiv ℝ u x x - 2 * ‖x‖ ^ 2 * fderiv ℝ u x e := by
  have hs (j : ι) :
      edge 1 x * innerSL ℝ (b j) x * spin u e (b j) x =
      2 * ⟪x,e⟫ * (⟪b j,x⟫ * fderiv ℝ u x (b j)) -
      (2 * fderiv ℝ u x e) * ‖⟪b j,x⟫‖ ^ 2 := by
    have he : edge 1 x = 2 := by simp [edge]
    rw [he,innerSL_apply_apply,spin,real_inner_comm (b j) x,
      Real.norm_eq_abs,sq_abs]
    ring
  simp only [hs]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,← Finset.mul_sum,sum_direction b,
    b.sum_sq_norm_inner_right]
  ring

end Elastic.RadialTest
