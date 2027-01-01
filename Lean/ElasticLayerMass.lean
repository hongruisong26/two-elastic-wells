import ElasticLayer

open MeasureTheory Metric Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
namespace Elastic.Endpoint
variable {n : ℕ}
local notation "X" => Fin (n+2) → ℝ
variable {ψ : ℝ → ℝ}

def layer (ψ : ℝ → ℝ) (s : ℝ) (x : X) := (1 - ψ (s * x 0) / 2) • x

def basis0 (n : ℕ) : Fin (n+2) → ℝ := Pi.single 0 1

theorem derivative (h : Differentiable ℝ ψ) (s : ℝ) (x w : X) :
    fderiv ℝ (layer ψ s) x w =
      (1 - ψ (s * x 0) / 2) • w + (-(s * deriv ψ (s * x 0) * w 0) / 2) • x := by
  let p := ContinuousLinearMap.proj (R := ℝ) (φ := fun _ : Fin (n+2) => ℝ) 0
  have hp : HasFDerivAt (fun x : X => x 0) p x := p.hasFDerivAt
  have hd := (h (s*x 0)).hasDerivAt.comp_hasFDerivAt x (hp.const_mul s)
  have hf := ((hd.mul_const (2:ℝ)⁻¹).const_sub 1).smul (hasFDerivAt_id x)
  unfold layer
  simp only [div_eq_mul_inv]
  erw [hf.fderiv]
  simp [p]
  module

theorem entry (h : Differentiable ℝ ψ) {s : ℝ} (hs : 0 < s) (x : X) :
    |(fderiv ℝ (layer ψ s) x (basis0 n)) 1| =
    (s/2 * |deriv ψ (s * x 0)|) * |x 1| := by
  rw [derivative h]
  simp [basis0,abs_mul,abs_div,abs_of_pos hs]
  apply Or.inl
  ring

theorem rescale {s : ℝ} (hs : 0 < s) (g : ℝ → ℝ) :
    (∫ x in Ioo (-s⁻¹) s⁻¹, (s/2)*g (s*x)) = (∫ t in Ioo (-1:ℝ) 1, g t)/2 := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,integral_const_mul,
    ← intervalIntegral.integral_of_le (by linarith [inv_pos.mpr hs] : -s⁻¹ ≤ s⁻¹),
    intervalIntegral.integral_comp_mul_left g hs.ne',mul_neg,mul_inv_cancel₀ hs.ne',
    intervalIntegral.integral_of_le (by norm_num : (-1:ℝ) ≤ 1),smul_eq_mul,
    ← setIntegral_congr_set Ioo_ae_eq_Ioc]
  field_simp

theorem mass (n : ℕ) (h : Differentiable ℝ ψ) {s : ℝ} (hs : 0 < s) :
    (∫ x in strip n s⁻¹, |(fderiv ℝ (layer ψ s) x (basis0 n)) 1|) =
      (2:ℝ)^n / 2 * ∫ t in Ioo (-1:ℝ) 1, |deriv ψ t| := by
  simp_rw [entry h hs]
  rw [strip_integral n s⁻¹ (fun t => s/2 * |deriv ψ (s*t)|) (fun t => |t|),
    abs_integral,rescale hs (fun t => |deriv ψ t|)]
  ring

end Elastic.Endpoint
end
