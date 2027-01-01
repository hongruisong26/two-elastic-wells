import ElasticDensityKernel

/-! A uniform L¹ operator bound for a convolution followed by contraction. -/
noncomputable section
namespace Elastic.Density
open MeasureTheory Metric Module Filter Set ContinuousLinearMap
open scoped Topology ENNReal NNReal ContDiff Convolution

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

def shrink (a : E) (t : ℝ) (x : E) := a + t • (x - a)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem shrink_deriv (a x : E) (t : ℝ) :
    HasFDerivAt (shrink a t) (t • ContinuousLinearMap.id ℝ E) x :=
  (((hasFDerivAt_id (𝕜 := ℝ) x).sub_const a).const_smul t).const_add a

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem shrink_inside {a x : E} {r s t : ℝ} (ht : 0 ≤ t)
    (hs : s + t * r < r) (hx : x ∈ ball a r) :
    closedBall (shrink a t x) s ⊆ ball a r := by
  intro y hy
  have ha : dist (shrink a t x) a ≤ t * r := by
    rw [shrink, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg ht,
      ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (mem_ball.mp hx).le ht
  exact mem_ball.mpr ((dist_triangle y _ a).trans_lt
    ((add_le_add (mem_closedBall.mp hy) ha).trans_lt hs))

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem shrink_near {a x y : E} {r s t : ℝ} (ht : t ≤ 1)
    (hx : x ∈ ball a r) (hy : y ∈ ball (shrink a t x) s) :
    dist y x < s + (1-t)*r := by
  have ha : dist (shrink a t x) x ≤ (1-t)*r := by
    rw [dist_comm, dist_eq_norm]
    have he : x - shrink a t x = (1-t) • (x-a) := by
      rw [shrink, sub_smul, one_smul]
      abel
    rw [he, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr ht), ← dist_eq_norm]
    exact mul_le_mul_of_nonneg_left (mem_ball.mp hx).le (sub_nonneg.mpr ht)
  exact (dist_triangle y _ x).trans_lt (add_lt_add_of_lt_of_le (mem_ball.mp hy) ha)

theorem shrink_integrable {Y : Type*} [NormedAddCommGroup Y] {h : E → Y}
    (ih : Integrable h) (a : E) {t : ℝ} (ht : 0 < t) :
    Integrable (fun x => h (shrink a t x)) :=
  ((ih.comp_add_left a).comp_smul ht.ne').comp_sub_right a

theorem shrink_cost {h : E → ℝ} (ih : Integrable h) (hp : ∀ x, 0 ≤ h x)
    (a : E) (U : Set E) {t : ℝ} (ht : 1/2 ≤ t) :
    (∫ x in U, h (shrink a t x)) ≤ 2 ^ finrank ℝ E * (∫ x, h x) := by
  have hp' : 0 < t := by linarith
  refine (setIntegral_le_integral (shrink_integrable ih a hp')
    (Eventually.of_forall fun _ => hp _)).trans ?_
  unfold shrink
  rw [integral_sub_right_eq_self (fun x => h (a + t • x)) a,
    Measure.integral_comp_smul_of_nonneg volume (fun x => h (a + x)) t (hR := hp'.le),
    integral_add_left_eq_self h a, smul_eq_mul, ← inv_pow]
  have hti : t⁻¹ ≤ 2 := (inv_le_iff_one_le_mul₀ hp').mpr (by linarith)
  exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hti _)
    (integral_nonneg hp)

namespace Kernel
variable {s : ℝ} {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

theorem op_pos (b : Kernel E s) {h : E → ℝ} (hp : ∀ x, 0 ≤ h x) (x : E) :
    0 ≤ b.op h x := by
  rw [op, convolution_lsmul]
  exact integral_nonneg fun u => mul_nonneg (b.pos u) (hp _)

theorem op_mass (b : Kernel E s) {h : E → ℝ} (ih : Integrable h) :
    (∫ x, b.op h x) = ∫ x, h x := by
  rw [op, integral_convolution _ b.integ ih, b.mass, lsmul_apply, one_smul]

theorem op_sub (b : Kernel E s) {h g : E → Y} (ih : Integrable h)
    (ig : Integrable g) (x : E) :
    ‖b.op h x - b.op g x‖ ≤ b.op (fun y => ‖h y - g y‖) x := by
  have jh : Integrable (fun u => b.φ u • h (x-u)) := (b.exists_at ih x).integrable
  have jg : Integrable (fun u => b.φ u • g (x-u)) := (b.exists_at ig x).integrable
  rw [op, op, op, convolution_lsmul, convolution_lsmul, convolution_lsmul, ← integral_sub jh jg]
  refine (norm_integral_le_integral_norm _).trans_eq ?_
  apply integral_congr_ae
  filter_upwards with u
  rw [← smul_sub, norm_smul, Real.norm_of_nonneg (b.pos u), smul_eq_mul]

theorem op_uniform [CompleteSpace Y] (b : Kernel E s) {g : E → Y} (cg : Continuous g)
    {ε δ t r : ℝ} {a x : E} (he : 0 ≤ ε) (ht : t ≤ 1)
    (hc : ∀ u v, dist u v < δ → dist (g u) (g v) < ε)
    (hs : s + (1-t)*r ≤ δ) (hx : x ∈ ball a r) :
    dist (b.op g (shrink a t x)) (g x) ≤ ε :=
  dist_convolution_le he b.supp b.pos b.mass cg.aestronglyMeasurable
    (fun _ hy => (hc _ _ ((shrink_near ht hx hy).trans_le hs)).le)

end Kernel
end Elastic.Density
