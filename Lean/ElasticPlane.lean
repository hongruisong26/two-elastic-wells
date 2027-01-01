import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

/-! The two planar tests. Fix the other n-2 coordinates. These are real
derivatives, assuming equality of the mixed derivatives at a point. -/
namespace Elastic.Plane
noncomputable section
def dx (u : ℝ → ℝ → ℝ) (x y : ℝ) := deriv (fun t => u t y) x
def dy (u : ℝ → ℝ → ℝ) (x y : ℝ) := deriv (u x) y

/-- For w=(p,q) the flux is (d*p-b*q,a*q-c*p), i.e. (tr J I-J)w.
Here J has rows (a,b),(c,d). -/
theorem flux {u v p q : ℝ → ℝ → ℝ} {x y e f i j k l : ℝ}
    (huxy : HasDerivAt (fun t => dy u t y) e x)
    (huyx : HasDerivAt (dx u x) e y)
    (hvxy : HasDerivAt (fun t => dy v t y) f x)
    (hvyx : HasDerivAt (dx v x) f y)
    (hpx : HasDerivAt (fun t => p t y) i x)
    (hpy : HasDerivAt (p x) j y)
    (hqx : HasDerivAt (fun t => q t y) k x)
    (hqy : HasDerivAt (q x) l y) :
    deriv (fun t => dy v t y * p t y - dy u t y * q t y) x +
    deriv (fun t => dx u x t * q x t - dx v x t * p x t) y =
      dy v x y * i - dy u x y * k + dx u x y * l - dx v x y * j := by
  have hx := ((hvxy.fun_mul hpx).sub (huxy.fun_mul hqx)).deriv
  have hy := ((huyx.fun_mul hqy).sub (hvyx.fun_mul hpy)).deriv
  simp only [Pi.sub_def] at hx hy
  rw [hx, hy]
  ring

theorem determinant_flux {u v : ℝ → ℝ → ℝ} {x y e f : ℝ}
    (huxy : HasDerivAt (fun t => dy u t y) e x)
    (huyx : HasDerivAt (dx u x) e y)
    (hvxy : HasDerivAt (fun t => dy v t y) f x)
    (hvyx : HasDerivAt (dx v x) f y)
    (ux : DifferentiableAt ℝ (fun t => u t y) x)
    (uy : DifferentiableAt ℝ (u x) y)
    (vx : DifferentiableAt ℝ (fun t => v t y) x)
    (vy : DifferentiableAt ℝ (v x) y) :
    deriv (fun t => dy v t y * u t y - dy u t y * v t y) x +
    deriv (fun t => dx u x t * v x t - dx v x t * u x t) y =
    2 * (dx u x y * dy v x y - dy u x y * dx v x y) := by
  rw [flux (p := u) (q := v) huxy huyx hvxy hvyx ux.hasDerivAt uy.hasDerivAt
    vx.hasDerivAt vy.hasDerivAt]
  unfold dx dy
  ring

theorem trace_flux {u v : ℝ → ℝ → ℝ} {x y e f : ℝ}
    (huxy : HasDerivAt (fun t => dy u t y) e x)
    (huyx : HasDerivAt (dx u x) e y)
    (hvxy : HasDerivAt (fun t => dy v t y) f x)
    (hvyx : HasDerivAt (dx v x) f y) :
    deriv (fun t => dy v t y * t - dy u t y * y) x +
    deriv (fun t => dx u x t * t - dx v x t * x) y =
    dx u x y + dy v x y := by
  have h := flux (p := fun s _ => s) (q := fun _ t => t) huxy huyx hvxy hvyx
    (hasDerivAt_id' x) (hasDerivAt_const y x) (hasDerivAt_const x y) (hasDerivAt_id' y)
  simpa only [mul_zero, mul_one, sub_zero, add_comm] using h

/-- Lower bound from the symmetric part without assuming symmetry. -/
theorem determinant_sign {a b c d τ : ℝ} (ht : 0 ≤ τ)
    (h : ∀ x y : ℝ, τ*(x^2+y^2) ≤ x*(a*x+b*y)+y*(c*x+d*y)) :
    τ^2 ≤ a*d-b*c := by
  have ha : 0 ≤ a-τ := by linarith [h 1 0]
  have hd : 0 ≤ d-τ := by linarith [h 0 1]
  have disc : 0 ≤ 4*(a-τ)*(d-τ)-(b+c)^2 := by
    rcases ha.eq_or_lt with h0 | hpos
    · have eq : b+c = 0 := by
        have e : a = τ := by linarith
        subst a
        have r : (b+c)^2 ≤ 0 := by
          linarith only [h (-((d-τ)+1)) (b+c)]
        nlinarith [sq_nonneg (b+c)]
      rw [eq, ← h0]; simp
    · apply nonneg_of_mul_nonneg_right _ hpos
      linarith only [h (-(b+c)) (2*(a-τ))]
  linarith only [disc, sq_nonneg (b-c), mul_nonneg ht ha, mul_nonneg ht hd]

theorem perturb_det {a b c d A B C D L e : ℝ}
    (ha : |a| ≤ L) (hb : |b| ≤ L) (hC : |C| ≤ L) (hD : |D| ≤ L)
    (ea : |a-A| ≤ e) (eb : |b-B| ≤ e) (ec : |c-C| ≤ e) (ed : |d-D| ≤ e) :
    A*D-B*C-4*L*e ≤ a*d-b*c := by
  have aux : ∀ s t : ℝ, |s| ≤ L → |t| ≤ e → -L*e ≤ s*t ∧ s*t ≤ L*e := by
    intro s t hs ht
    rw [neg_mul]
    apply abs_le.mp
    rw [abs_mul]
    exact mul_le_mul hs ht (abs_nonneg _) ((abs_nonneg _).trans hs)
  linarith only [(aux a _ ha ed).1, (aux D _ hD ea).1,
    (aux b _ hb ec).2, (aux C _ hC eb).2]

theorem tangential (a b c d x y : ℝ) :
    (x^2+y^2)*(a+d)-(x*(a*x+b*y)+y*(c*x+d*y)) =
    (-y)*(a*(-y)+b*x)+x*(c*(-y)+d*x) := by ring

/-- Uniform frame inequality in an adapted orthonormal basis.
For each j, both tilted planes keep the y direction. -/
theorem frames {ι : Type*} [Fintype ι] (x y c s : ℝ) (w : ι → ℝ) :
    min 1 (2*s^2)*(x^2+y^2+∑ j, (w j)^2) ≤
      x^2+y^2+∑ j, ((c*x+s*w j)^2+y^2+(c*x-s*w j)^2+y^2) := by
  rw [mul_add, Finset.mul_sum]
  apply add_le_add
  · exact mul_le_of_le_one_left (by positivity) (min_le_left _ _)
  · apply Finset.sum_le_sum
    intro j _
    have h := mul_le_mul_of_nonneg_right (min_le_right (1:ℝ) (2*s^2)) (sq_nonneg (w j))
    linarith only [h,sq_nonneg (c*x),sq_nonneg y]
end
end Elastic.Plane
