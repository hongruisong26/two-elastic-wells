import ElasticRadialTest
import ElasticDirectColumn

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

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]

local notation "mB" => μ.real (ball (0:E) 1)
local notation "dE" => (fun v : E → E => ∫ x in B, infDist (fderiv ℝ v x) (SO E) ∂μ)

open Elastic.RadialTest
local notation "N" => (Fintype.card ι : ℝ)
variable {D : ℝ}

omit [DecidableEq ι] in
theorem moment_size (hv : LipschitzWith L v) (i : ι) :
    ‖∫ x in B, ⟪x,b i⟫ • v x ∂μ‖ ≤ (L:ℝ) * mB := by
  have h : ‖∫ x in B, (1 - ‖x‖ ^ 2) • fderiv ℝ v x (b i) ∂μ‖ ≤ (L:ℝ) * mB := by
    apply norm_setIntegral_le_of_norm_le_const measure_ball_lt_top
    intro x hx
    rw [mem_ball,dist_zero_right] at hx
    have hs := weight_mem 1 x
    rw [weight_in 1 hx.le,pow_one] at hs
    rw [norm_smul,Real.norm_of_nonneg hs.1]
    apply (mul_le_of_le_one_left (norm_nonneg _) hs.2).trans
    have hh := (fderiv ℝ v x).le_opNorm (b i)
    rw [b.orthonormal.1 i,mul_one] at hh
    exact hh.trans (norm_fderiv_le_of_lipschitz ℝ hv)
  rw [weighted μ b hv i,norm_smul,Real.norm_of_nonneg (by norm_num : (0:ℝ) ≤ 2)] at h
  linarith [show 0 ≤ (L:ℝ) * mB by positivity]

theorem column_square (hd : 0 < D)
    (hD : ∀ F : E →L[ℝ] E, ‖F‖ ≤ (L:ℝ) → ‖F - cof b F‖ ≤ D * infDist F (SO E))
    (hp : PiolaTest b μ) (hv : LipschitzWith L v) (i : ι) :
    (nE+2)^2 * ‖∫ x in B, ⟪x,b i⟫ • v x ∂μ‖^2 ≤
      ‖∫ x in B, fderiv ℝ v x (b i) ∂μ‖^2 +
      (N*D*(3*((nE+2)*((L:ℝ)*mB)))) * dE v := by
  let y := ∫ x in B, ⟪x,b i⟫ • v x ∂μ
  let z := ∫ x in B, fderiv ℝ v x (b i) ∂μ
  let a := (nE+2) • y
  have ha : ‖a‖ = (nE+2)*‖y‖ := by
    unfold a
    rw [norm_smul,Real.norm_of_nonneg (by positivity : (0:ℝ) ≤ nE+2)]
  have h₁ : 2*(0+‖a‖)+‖a‖ ≤ 3*((nE+2)*((L:ℝ)*mB)) := by
    rw [ha]
    linarith only [mul_le_mul_of_nonneg_left (moment_size b μ hv i)
      (show 0 ≤ nE+2 by positivity)]
  have h₂ : 0 ≤ dE v := integral_nonneg (fun _ => infDist_nonneg)
  have h := (abs_le.mp (mean_column b μ hd hD hp hv i a)).1
  have hh := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left h₁ (show 0 ≤ N * D by positivity)) h₂
  change _ ≤ ⟪a, (2:ℝ) • z - (nE+2) • ((2:ℝ) • y)⟫ at h
  rw [smul_comm (nE+2) (2:ℝ) y,inner_sub_right,real_inner_smul_right,real_inner_smul_right] at h
  change _ ≤ 2*⟪a,z⟫ - 2*⟪a,a⟫ at h
  rw [real_inner_self_eq_norm_sq] at h
  have hsq := sq_nonneg ‖a-z‖
  rw [norm_sub_sq_real] at hsq
  change _ * ‖y‖^2 ≤ ‖z‖^2 + _
  rw [← mul_pow,← ha]
  linarith only [hh,h,hsq]

end Elastic.Direct
end
