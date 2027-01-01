import ElasticDirectCof

open Filter Elastic.Radial MeasureTheory Metric Set Module Elastic.Rank
open scoped RealInnerProductSpace Topology ENNReal NNReal
noncomputable section
namespace Elastic.Direct
open Elastic.Piola
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ E)

local notation "B" => ball (0:E) 1
local notation "nE" => (finrank ℝ E : ℝ)
variable {K L : ℝ≥0} {v w : E → E}

omit [FiniteDimensional ℝ E] in
theorem cutoff {M : ℝ≥0} (hw : LipschitzWith K w) (h0 : ‖w 0‖ ≤ (M:ℝ)) :
    LipschitzWith (2*(M+K)+K) (fun x => weight 1 x • w x) := by
  have hp (x y : E) (hx : ‖x‖ ≤ 1) :
      dist (weight 1 x • w x) (weight 1 y • w y) ≤ ↑(2*(M+K)+K) * dist x y := by
    have hw0 := hw.dist_le_mul x 0
    rw [dist_zero_right] at hw0
    have hb : ‖w x‖ ≤ (M:ℝ)+K := by
      have ht := dist_triangle (w x) (w 0) 0
      simp only [dist_zero_right] at ht
      linarith [mul_le_of_le_one_right K.coe_nonneg hx]
    have hw1 := (weight_lip 1).dist_le_mul x y
    have hk := hw.dist_le_mul x y
    rw [dist_eq_norm] at hw1 hk ⊢
    rw [show weight 1 x • w x - weight 1 y • w y =
      (weight 1 x-weight 1 y) • w x + weight 1 y • (w x-w y) by rw [sub_smul,smul_sub]; abel]
    apply (norm_add_le ..).trans
    rw [norm_smul,norm_smul,Real.norm_of_nonneg (weight_mem 1 y).1]
    have h1 := mul_le_mul hw1 hb (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul (weight_mem 1 y).2 hk (norm_nonneg _) zero_le_one
    push_cast at h1 ⊢
    linarith only [h1,h2]
  apply LipschitzWith.of_dist_le_mul
  intro x y
  by_cases hx : ‖x‖ ≤ 1
  · exact hp x y hx
  by_cases hy : ‖y‖ ≤ 1
  · rw [dist_comm,dist_comm x y]; exact hp y x hy
  rw [weight_out 1 (le_of_not_ge hx),weight_out 1 (le_of_not_ge hy),zero_smul,zero_smul,dist_self]
  positivity

omit [FiniteDimensional ℝ E] [DecidableEq ι] in
theorem trace_formula {x : E} (hx : x ∈ B) (dw : DifferentiableAt ℝ w x)
    (F : E →L[ℝ] E) :
    (∑ i, ⟪F (b i), fderiv ℝ (fun y => weight 1 y • w y) x (b i)⟫) =
    (1-‖x‖^2) * (∑ i, ⟪F (b i), fderiv ℝ w x (b i)⟫) - 2 * ⟪F x, w x⟫ := by
  rw [mem_ball,dist_zero_right] at hx
  obtain ⟨hw,he⟩ := weight_deriv 1 hx
  conv_rhs => rhs; rhs; lhs; rw [← b.sum_repr' x, map_sum]
  rw [sum_inner,Finset.mul_sum,Finset.mul_sum,← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro i _
  rw [fderiv_fun_smul hw dw]
  simp [he,weight_in 1 hx.le,edge,inner_add_right,real_inner_smul_right,
    real_inner_smul_left,real_inner_comm (b i) x]
  ring

end Elastic.Direct
end
