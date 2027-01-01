import ElasticRadialTest
import ElasticDirectTesting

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

theorem mean_column (hd : 0 < D)
    (hD : ∀ F : E →L[ℝ] E, ‖F‖ ≤ (L:ℝ) → ‖F - cof b F‖ ≤ D * infDist F (SO E))
    (hp : PiolaTest b μ) (hv : LipschitzWith L v) (i : ι) (a : E) :
    |⟪a, (2:ℝ) • (∫ x in B, fderiv ℝ v x (b i) ∂μ) -
        (nE+2) • ((2:ℝ) • (∫ x in B, ⟪x,b i⟫ • v x ∂μ))⟫| ≤
      N * D * (2 * (0 + ‖a‖) + ‖a‖) * dE v := by
  let W : E →L[ℝ] E := (innerSL ℝ (b i)).smulRight a
  have hW (x:E) : W x = ⟪b i,x⟫ • a := rfl
  have hLip : LipschitzWith ‖a‖₊ W := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm, ← map_sub,hW,norm_smul,Real.norm_eq_abs,coe_nnNorm,dist_eq_norm,mul_comm]
    exact mul_le_mul_of_nonneg_left ((abs_real_inner_le_norm (b i) (x-y)).trans
      (by rw [b.orthonormal.1 i, one_mul])) (norm_nonneg a)
  have ht := tested b μ hd hD hp hv hLip (M := 0) (by simp)
  rw [← weighted μ b hv i, ← field μ hv (b i),
    ← integral_inner (𝕜 := ℝ) (field_integrable μ hv (b i))]
  simp only [NNReal.coe_zero,coe_nnNorm] at ht
  rw [← abs_neg,← integral_neg]
  refine (le_of_eq (congrArg abs (integral_congr_ae ?_))).trans ht
  filter_upwards with x
  rw [W.fderiv]
  have hs (F : E →L[ℝ] E) : (∑ j, ⟪F (b j), W (b j)⟫) = ⟪F (b i),a⟫ := by
    simp only [hW,real_inner_smul_right,orthonormal_iff_ite.mp b.orthonormal]
    simp
  rw [hs,hW,inner_sub_right,real_inner_smul_right,real_inner_smul_right,real_inner_smul_right,
    real_inner_comm (b i) x,real_inner_comm a (fderiv ℝ v x x),real_inner_comm a (fderiv ℝ v x (b i))]
  ring

end Elastic.Direct
end
