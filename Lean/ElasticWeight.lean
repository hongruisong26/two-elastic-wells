import Mathlib.Analysis.InnerProductSpace.Calculus
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open MeasureTheory Metric Filter Set Topology
open scoped RealInnerProductSpace NNReal ENNReal
noncomputable section
namespace Elastic.Radial
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- We retain the factor 2k rather than dividing the weight by it. -/
def weight (k : ℕ) (x : E) : ℝ := 1 - (min ‖x‖ 1)^(2*k)
def edge (k : ℕ) (x : E) : ℝ := (2*(k:ℝ)) * (‖x‖^2)^(k-1)

omit [InnerProductSpace ℝ E] in
theorem weight_mem (k : ℕ) (x : E) : weight k x ∈ Icc (0:ℝ) 1 := by
  have h : 0 ≤ min ‖x‖ 1 := le_min (norm_nonneg _) zero_le_one
  unfold weight
  exact ⟨sub_nonneg.mpr (pow_le_one₀ h (min_le_right _ _)),
    sub_le_self _ (pow_nonneg h _)⟩

omit [InnerProductSpace ℝ E] in
theorem weight_in (k : ℕ) {x : E} (h : ‖x‖ ≤ 1) :
    weight k x = 1 - (‖x‖^2)^k := by
  rw [weight,min_eq_left h,pow_mul]

omit [InnerProductSpace ℝ E] in
theorem weight_out (k : ℕ) {x : E} (h : 1 ≤ ‖x‖) : weight k x = 0 := by
  rw [weight,min_eq_right h,one_pow,sub_self]

omit [InnerProductSpace ℝ E] in
theorem weight_lip (k : ℕ) : LipschitzWith (↑(2*k:ℕ)) (weight k : E → ℝ) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  let g := fun x : E => min ‖x‖ 1
  have gl : LipschitzWith 1 g := by
    simpa using (lipschitzWith_one_norm (E := E)).min (LipschitzWith.const (1:ℝ))
  have h (z : E) : |g z| ≤ 1 := by
    rw [abs_of_nonneg (le_min (norm_nonneg _) zero_le_one)]
    exact min_le_right _ _
  have e : |g x-g y| ≤ dist x y := by simpa [Real.dist_eq] using gl.dist_le_mul x y
  rw [Real.dist_eq,weight,weight,sub_sub_sub_cancel_left,abs_sub_comm]
  calc
    _ ≤ _ := abs_pow_sub_pow_le (g x) (g y) (2*k)
    _ ≤ dist x y * (↑(2*k:ℕ) : ℝ) * 1 := by
      refine mul_le_mul (mul_le_mul_of_nonneg_right e (by positivity)) ?_ (by positivity) (by positivity)
      exact pow_le_one₀ (by positivity) (max_le (h x) (h y))
    _ = _ := by simp only [mul_one,NNReal.coe_natCast,mul_comm]

theorem weight_support [FiniteDimensional ℝ E] (k : ℕ) :
    HasCompactSupport (weight k : E → ℝ) := by
  apply HasCompactSupport.of_support_subset_isCompact (isCompact_closedBall (0:E) 1)
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  exact le_of_not_gt fun h => hx (weight_out k h.le)

omit [InnerProductSpace ℝ E] in
theorem product_lip {u : E → ℝ} {K : ℝ≥0} (hu : LipschitzWith K u) (k : ℕ) :
    ∃ L : ℝ≥0, LipschitzWith L (fun x => weight k x * u x) := by
  let M := ‖u 0‖₊ + K
  let R : ℝ≥0 := (2*k:ℕ)
  refine ⟨R*M + K, LipschitzWith.of_dist_le_mul ?_⟩
  have hm (x : E) (hx : ‖x‖ ≤ 1) : |u x| ≤ (M : ℝ) := by
    have e := hu.dist_le_mul x 0
    rw [dist_zero_right] at e
    have h := dist_triangle (u x) (u 0) 0
    simp only [dist_zero_right] at h
    rw [← Real.norm_eq_abs]
    unfold M
    rw [NNReal.coe_add,coe_nnNorm]
    linarith [mul_le_of_le_one_right K.coe_nonneg hx]
  have h (x y : E) (hx : ‖x‖ ≤ 1) :
      dist (weight k x * u x) (weight k y * u y) ≤ ↑(R*M + K) * dist x y := by
    have hw := (weight_lip k).dist_le_mul x y
    have hu' := hu.dist_le_mul x y
    rw [Real.dist_eq] at hw hu' ⊢
    rw [show weight k x * u x - weight k y * u y =
      (weight k x-weight k y)*u x + weight k y*(u x-u y) by ring]
    apply (abs_add_le _ _).trans
    rw [abs_mul,abs_mul,abs_of_nonneg (weight_mem k y).1,NNReal.coe_add,NNReal.coe_mul]
    have f1 := mul_le_mul hw (hm x hx) (abs_nonneg _) (by positivity)
    have f2 := mul_le_mul (weight_mem k y).2 hu' (abs_nonneg _) zero_le_one
    unfold R
    linarith only [f1,f2]
  intro x y
  by_cases hx : ‖x‖ ≤ 1
  · exact h x y hx
  by_cases hy : ‖y‖ ≤ 1
  · rw [dist_comm,dist_comm x y]
    exact h y x hy
  rw [weight_out k (le_of_not_ge hx),weight_out k (le_of_not_ge hy),zero_mul,zero_mul,dist_self]
  positivity

theorem weight_deriv (k : ℕ) {x : E} (h : ‖x‖ < 1) :
    DifferentiableAt ℝ (weight k) x ∧
    ∀ e : E, fderiv ℝ (weight k) x e = -(edge k x * ⟪x,e⟫) := by
  have hx : weight k =ᶠ[𝓝 x] (fun y : E => 1 - (‖y‖^2)^k) := by
    filter_upwards [continuous_norm.continuousAt.eventually (gt_mem_nhds h)] with y hy
    exact weight_in k (le_of_lt hy)
  have ha := ((((hasFDerivAt_id (𝕜 := ℝ) x).norm_sq.pow k).const_sub 1).congr_of_eventuallyEq hx)
  refine ⟨ha.differentiableAt, fun e => ?_⟩
  rw [ha.fderiv]
  simp [edge,nsmul_eq_mul]
  ring

theorem off_support {x : E} (hx : 1 < ‖x‖) (k : ℕ) (u : E → ℝ) :
    fderiv ℝ (fun y => weight k y*u y) x = 0 := by
  have he : (fun y => weight k y*u y) =ᶠ[𝓝 x] (fun _ => (0 : ℝ)) := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds hx)] with y hy
    rw [weight_out k (le_of_lt hy),zero_mul]
  rw [he.fderiv_eq]
  simp

theorem weighted_partial {x : E} {u : E → ℝ} (h : ‖x‖ < 1)
    (du : DifferentiableAt ℝ u x) (k : ℕ) (e : E) :
    fderiv ℝ (fun y => weight k y*u y) x e =
    weight k x * fderiv ℝ u x e - edge k x * ⟪x,e⟫ * u x := by
  obtain ⟨hi,he⟩ := weight_deriv k h
  rw [fderiv_fun_mul hi du,add_apply,smul_apply,
    smul_apply, he e, smul_eq_mul,smul_eq_mul]
  ring

end Elastic.Radial
end
