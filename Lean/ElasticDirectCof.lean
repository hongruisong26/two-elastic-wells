import ElasticPiolaDef
import ElasticMain

open Matrix MeasureTheory Metric Set Module Elastic.Rank
open scoped RealInnerProductSpace Topology ENNReal NNReal
noncomputable section
namespace Elastic.Direct
open Elastic.Piola
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ E)

theorem rotation {R : E →L[ℝ] E} (h : R ∈ SO E) : cof b R = R := by
  let r : E →ₗᵢ[ℝ] E := ⟨R.toLinearMap,h.2⟩
  have hd : (mat b R).det = 1 := by rw [mat, LinearMap.det_toMatrix]; exact h.1
  have hi : (mat b R).transpose * mat b R = 1 := by
    ext i j
    rw [Matrix.mul_apply]
    simp_rw [transpose_apply, mat_apply]
    conv_lhs =>
      arg 2; ext k; lhs; rw [real_inner_comm]
    rw [b.sum_inner_mul_inner,show ⟪R (b i), R (b j)⟫ = ⟪b i,b j⟫ from r.inner_map_map ..]
    simp [orthonormal_iff_ite.mp b.orthonormal, Matrix.one_apply]
  have he : (mat b R).adjugate = (mat b R).transpose := by
    calc
      _ = (mat b R).adjugate * (mat b R * (mat b R).transpose) := by
        rw [mul_eq_one_comm.mp hi, Matrix.mul_one]
      _ = _ := by rw [← mul_assoc, Matrix.adjugate_mul,hd, one_smul,one_mul]
  have hm : mat b (cof b R) = mat b R := by rw [mat_cof,he,transpose_transpose]
  exact ContinuousLinearMap.coe_injective ((LinearMap.toMatrix b.toBasis b.toBasis).injective hm)

omit [Fintype ι] in
private theorem smooth_prod {X : Type*} [NormedAddCommGroup X] [NormedSpace ℝ X]
    (f : ι → X → ℝ) (hf : ∀ i, ContDiff ℝ 1 (f i)) (s : Finset ι) :
    ContDiff ℝ 1 (fun x => ∏ i ∈ s, f i x) := by
  induction s using Finset.induction_on with
  | empty => simp; exact contDiff_const
  | @insert i s hi ih =>
    simp_rw [Finset.prod_insert hi]
    exact (hf i).mul ih

theorem smooth_cof : ContDiff ℝ 1 (fun F => cof b F) := by
  let T : (ι → ι → ℝ) →ₗ[ℝ] (E →L[ℝ] E) :=
    { toFun := fun A => (Matrix.toLin b.toBasis b.toBasis (Matrix.of A)).toContinuousLinearMap
      map_add' := by intro x y; rw [show Matrix.of (x+y) = Matrix.of x + Matrix.of y by rfl, map_add]; rfl
      map_smul' := by intro r x; rw [show Matrix.of (r • x) = r • Matrix.of x by rfl, map_smul]; rfl }
  let W := fun F : E →L[ℝ] E => fun i j => (mat b F).adjugate j i
  suffices hw : ContDiff ℝ 1 W from T.toContinuousLinearMap.contDiff.comp hw
  apply contDiff_pi.mpr
  intro i
  apply contDiff_pi.mpr
  intro j
  simp only [W, adjugate_apply, Matrix.det_apply]
  apply ContDiff.sum
  intro σ _
  have hp := smooth_prod (fun k (F:E →L[ℝ] E) =>
    ((mat b F).updateRow i (Pi.single j 1)) (σ k) k) (by
      intro k
      simp only [Matrix.updateRow_apply,mat_apply]
      split_ifs
      · exact contDiff_const
      · exact contDiff_const.inner ℝ (contDiff_id.clm_apply contDiff_const)) Finset.univ
  rcases Int.units_eq_one_or (Equiv.Perm.sign σ) with h|h <;> rw [h]
  · simp only [one_smul]; exact hp
  · exact (show ContDiff ℝ 1 (fun F : E →L[ℝ] E => (-1:ℤ) • ∏ k, ((mat b F).updateRow i (Pi.single j 1)) (σ k) k) by simpa using hp.neg)

theorem cof_dist (L : ℝ≥0) :
    ∃ D : ℝ, 0 < D ∧ ∀ F : E →L[ℝ] E, ‖F‖ ≤ (L:ℝ) →
       ‖F - cof b F‖ ≤ D * infDist F (SO E) := by
  obtain ⟨D,hD⟩ := (smooth_cof b).contDiffOn.exists_lipschitzOnWith one_ne_zero
    (convex_closedBall (0:E →L[ℝ] E) ((L:ℝ)+1)) (isCompact_closedBall ..)
  refine ⟨1+D, by positivity, ?_⟩
  intro F hF
  obtain ⟨R,hR,h⟩ := compact_SO.exists_infDist_eq_dist Elastic.Sign.SO_nonempty F
  have hR1 := R.opNorm_le_bound zero_le_one (fun x => by rw [hR.2,one_mul])
  have hb := hD.dist_le_mul F (by rw [mem_closedBall,dist_zero_right]; linarith)
    R (by rw [mem_closedBall,dist_zero_right]; linarith [L.coe_nonneg])
  rw [rotation b hR,dist_comm (cof b F)] at hb
  rw [← dist_eq_norm,h,add_mul,one_mul]
  exact (dist_triangle F R _).trans (add_le_add le_rfl hb)

end Elastic.Direct
end
