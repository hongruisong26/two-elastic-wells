import ElasticPiolaAlg
import Mathlib.Analysis.Calculus.FDeriv.Symmetric
import Mathlib.Analysis.InnerProductSpace.Calculus

/-! The pointwise row-divergence identity. -/
noncomputable section
namespace Elastic.Piola
open scoped RealInnerProductSpace ContDiff
open Finset Equiv
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  (b : OrthonormalBasis ι ℝ E) {v : E → E}

theorem entry_smooth (hv : ContDiff ℝ ∞ v) (i j : ι) :
    ContDiff ℝ ∞ (fun y => mat b (fderiv ℝ v y) i j) := by
  simp_rw [mat_apply]
  have hd : ContDiff ℝ ∞ (fderiv ℝ v) := hv.fderiv_right (by simp)
  exact contDiff_const.inner ℝ (hd.clm_apply contDiff_const)

theorem entry_deriv (hv : ContDiff ℝ ∞ v) (x : E) (i j k : ι) :
    fderiv ℝ (fun y => mat b (fderiv ℝ v y) i j) x (b k) =
      ⟪b i, fderiv ℝ (fderiv ℝ v) x (b k) (b j)⟫ := by
  have hd : ContDiff ℝ ∞ (fderiv ℝ v) := hv.fderiv_right (by simp)
  have hx := hd.differentiable (by simp) x
  simp_rw [mat_apply]
  rw [fderiv_inner_apply ℝ (differentiableAt_const _) (hx.clm_apply (differentiableAt_const _)),
    fderiv_clm_apply hx (differentiableAt_const _)]
  simp

def minorProd (v : E → E) (r : ι) (σ : Perm ι) (x : E) : ℝ :=
  ∏ i ∈ univ.erase r, mat b (fderiv ℝ v x) i (σ i)

theorem minor_smooth (hv : ContDiff ℝ ∞ v) (r : ι) (σ : Perm ι) :
    ContDiff ℝ ∞ (minorProd b v r σ) :=
  contDiff_prod (fun i _ => entry_smooth b hv i (σ i))

theorem minor_deriv (hv : ContDiff ℝ ∞ v) (x : E) (r : ι) (σ : Perm ι) :
    fderiv ℝ (minorProd b v r σ) x (b (σ r)) =
      ∑ k ∈ univ.erase r, (∏ i ∈ (univ.erase r).erase k, mat b (fderiv ℝ v x) i (σ i)) *
        ⟪b k, fderiv ℝ (fderiv ℝ v) x (b (σ r)) (b (σ k))⟫ := by
  unfold minorProd
  rw [fderiv_finsetProd (g := fun i y => mat b (fderiv ℝ v y) i (σ i))
    (fun i _ => (entry_smooth b hv i (σ i)).differentiable (by simp) x)]
  simp only [_root_.sum_apply, _root_.smul_apply, smul_eq_mul,
    entry_deriv b hv]

theorem divergence_zero (hv : ContDiff ℝ ∞ v) (x : E) (r : ι) :
    (∑ σ : Perm ι, parity σ * fderiv ℝ (minorProd b v r σ) x (b (σ r))) = 0 := by
  have hs : IsSymmSndFDerivAt ℝ v x := hv.contDiffAt.isSymmSndFDerivAt (by simp)
  simp_rw [minor_deriv b hv x, Finset.mul_sum]
  rw [sum_comm]
  refine sum_eq_zero fun k hk => ?_
  exact mixed_cancel (mat b (fderiv ℝ v x)) r k (mem_erase.mp hk).1
    (fun i j => ⟪b k, fderiv ℝ (fderiv ℝ v) x (b i) (b j)⟫)
    (fun i j => by rw [hs (b i) (b j)])

end Elastic.Piola
