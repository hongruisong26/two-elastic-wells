import Mathlib.Analysis.InnerProductSpace.Basic
import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Group.Integral
import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.Tactic.Abel
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity

open MeasureTheory Filter Metric
open scoped Topology NNReal
noncomputable section
namespace Elastic.Weak
variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

/-!
Opposite difference quotients on two factors give an exact identity at each
nonzero mesh size. The displacement on one factor is translated to the other
using Haar invariance. No second derivative or boundary integration is needed.
-/

def diff (u : E → ℝ) (e : E) (h : ℝ) (x : E) : ℝ :=
  h⁻¹ * (u (x + h • e) - u x)

def mesh (n : ℕ) : ℝ := 1 / ((n : ℝ) + 1)

theorem mesh_pos (n : ℕ) : 0 < mesh n := by unfold mesh; positivity

theorem mesh_le (n : ℕ) : mesh n ≤ 1 := by
  unfold mesh
  exact (div_le_one (by positivity)).mpr (by linarith [Nat.cast_nonneg (α := ℝ) n])

theorem mesh_tendsto : Tendsto mesh atTop (𝓝[≠] (0 : ℝ)) :=
  tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,
    Eventually.of_forall fun n => (mesh_pos n).ne'⟩

theorem neg_mesh_tendsto : Tendsto (fun n => -mesh n) atTop (𝓝[≠] (0 : ℝ)) := by
  rw [tendsto_nhdsWithin_iff]
  exact ⟨by simpa using (tendsto_nhdsWithin_iff.mp mesh_tendsto).1.neg,
    Eventually.of_forall fun n => neg_ne_zero.mpr (mesh_pos n).ne'⟩

theorem diff_continuous {u : E → ℝ} (hu : Continuous u) (e : E) (h : ℝ) :
    Continuous (diff u e h) := by unfold diff; fun_prop

theorem diff_bound {u : E → ℝ} {K : ℝ≥0} (hu : LipschitzWith K u)
    (e : E) (h : ℝ) (x : E) : ‖diff u e h x‖ ≤ (K : ℝ) * ‖e‖ := by
  by_cases hh : h = 0
  · simp only [diff, hh, inv_zero, zero_mul, norm_zero]
    positivity
  rw [diff, norm_mul, norm_inv]
  refine (mul_le_mul_of_nonneg_left (hu.norm_sub_le _ _) (by positivity)).trans_eq ?_
  rw [add_sub_cancel_left, norm_smul]
  have hp := norm_pos_iff.mpr hh
  field_simp

theorem diff_tendsto {u : E → ℝ} {x : E} (hu : DifferentiableAt ℝ u x) (e : E)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝[≠] (0 : ℝ))) :
    Tendsto (fun n => diff u e (a n) x) atTop (𝓝 (fderiv ℝ u x e)) := by
  have h : HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
    simpa using ((hasDerivAt_id' (0 : ℝ)).smul_const e).const_add x
  have h' : HasFDerivAt u (fderiv ℝ u x) (x + (0 : ℝ) • e) := by
    simpa using hu.hasFDerivAt
  have hd : HasDerivAt (fun t : ℝ => u (x + t • e)) (fderiv ℝ u x e) 0 :=
    h'.comp_hasDerivAt (f := fun t : ℝ => x + t • e) 0 h
  have ht := hd.tendsto_slope_zero
  simp only [zero_add, zero_smul, add_zero, smul_eq_mul] at ht
  exact ht.comp ha

theorem diff_swap (u : E → ℝ) (e f : E) (h k : ℝ) :
    diff (diff u f k) e h = diff (diff u e h) f k := by
  funext x
  unfold diff
  rw [add_right_comm x (h • e) (k • f)]
  ring

/-- A uniform support bound over the entire positive mesh. -/
theorem diff_vanish {u : E → ℝ} {R : ℝ} (hR : tsupport u ⊆ closedBall (0 : E) R)
    (e : E) (n : ℕ) {x : E} (hx : x ∉ closedBall (0 : E) (R + ‖e‖)) :
    diff u e (mesh n) x = 0 := by
  have h : R + ‖e‖ < dist x 0 := lt_of_not_ge (fun h => hx (mem_closedBall.mpr h))
  have hx₀ : x ∉ tsupport u := fun hx' =>
    h.not_ge (le_trans (mem_closedBall.mp (hR hx')) (le_add_of_nonneg_right (norm_nonneg e)))
  have hx₁ : x + mesh n • e ∉ tsupport u := by
    intro hx'
    have h₁ := mem_closedBall.mp (hR hx')
    have h₂ := dist_triangle x (x + mesh n • e) (0 : E)
    rw [add_comm x, dist_add_self_right, norm_smul, Real.norm_eq_abs,
      abs_of_pos (mesh_pos n)] at h₂
    rw [add_comm x] at h₁
    linarith [mul_le_of_le_one_left (norm_nonneg e) (mesh_le n)]
  rw [diff, image_eq_zero_of_notMem_tsupport hx₁, image_eq_zero_of_notMem_tsupport hx₀]
  ring

variable [MeasurableSpace E] [BorelSpace E]

omit [NormedSpace ℝ E] in
private theorem shift_pair (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (u v : E → ℝ) (a : E) :
    (∫ x, u (x + a) * v x ∂μ) = ∫ x, u x * v (x + -a) ∂μ := by
  simpa only [add_neg_cancel_right] using
    integral_add_right_eq_self (μ := μ) (fun x => u x * v (x + -a)) a

/-- The adjoint of a forward difference is the negative backward difference. -/
theorem diff_parts (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {u v : E → ℝ} (hu : Continuous u) (hv : Continuous v) (hs : HasCompactSupport u)
    (e : E) (h : ℝ) :
    (∫ x, diff u e h x * v x ∂μ) = -(∫ x, u x * diff v e (-h) x ∂μ) := by
  let a := h • e
  have i₀ : Integrable (fun x => u x * v x) μ :=
    (hu.mul hv).integrable_of_hasCompactSupport hs.mul_right
  have i₁ : Integrable (fun x => u (x + a) * v x) μ :=
    ((hu.comp (Homeomorph.addRight a).continuous).mul hv).integrable_of_hasCompactSupport
      (hs.comp_homeomorph (Homeomorph.addRight a)).mul_right
  have i₂ : Integrable (fun x => u x * v (x + -a)) μ :=
    (hu.mul (hv.comp (Homeomorph.addRight (-a)).continuous)).integrable_of_hasCompactSupport
      hs.mul_right
  have h₁ (x) : diff u e h x * v x = h⁻¹ * (u (x + a) * v x - u x * v x) := by
    unfold diff a
    ring
  have h₂ (x) : u x * diff v e (-h) x = -h⁻¹ * (u x * v (x + -a) - u x * v x) := by
    unfold diff a
    rw [neg_smul, inv_neg]
    ring
  simp only [h₁, h₂]
  rw [integral_const_mul, integral_const_mul, integral_sub i₁ i₀, integral_sub i₂ i₀,
    shift_pair]
  ring

/-- The mixed difference identity before passage to the limit. -/
theorem diff_commute (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {u v : E → ℝ} (hu : Continuous u) (hv : Continuous v) (hs : HasCompactSupport u)
    (e f : E) (h : ℝ) :
    (∫ x, diff u e h x * diff v f (-h) x ∂μ) =
      ∫ x, diff u f h x * diff v e (-h) x ∂μ := by
  rw [diff_parts μ hu (diff_continuous hv f _) hs,
    diff_parts μ hu (diff_continuous hv e _) hs, diff_swap v e f]

end Elastic.Weak
