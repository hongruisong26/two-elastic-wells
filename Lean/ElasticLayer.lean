import ElasticHigher
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.MeasureTheory.Integral.Pi
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

open MeasureTheory Metric Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
namespace Elastic.Endpoint
variable {n : ℕ}
local notation "X" => Fin (n+2) → ℝ

def strip (n : ℕ) (r : ℝ) : Set (Fin (n+2) → ℝ) :=
  univ.pi (Fin.cons (Ioo (-r) r) (fun _ : Fin (n+1) => Ioo (-1) 1))

theorem strip_mem {r : ℝ} {x : X} :
    x ∈ strip n r ↔ |x 0| < r ∧ ∀ i : Fin (n+1), |x i.succ| < 1 := by
  simp only [strip,Set.mem_pi,mem_univ,forall_const,Fin.forall_fin_succ,Fin.cons_zero,
    Fin.cons_succ,mem_Ioo,abs_lt]

theorem strip_meas (n : ℕ) (r : ℝ) : MeasurableSet (strip n r) := by
  apply MeasurableSet.univ_pi
  intro i
  cases i using Fin.cases <;> simp only [Fin.cons_zero, Fin.cons_succ] <;> exact measurableSet_Ioo

theorem strip_integral (n : ℕ) (r : ℝ) (g h : ℝ → ℝ) :
    (∫ x in strip n r, g (x 0) * h (x 1)) =
      (∫ t in Ioo (-r) r, g t) * (∫ t in Ioo (-1:ℝ) 1, h t) * 2^n := by
  let f : Fin (n+2) → ℝ → ℝ :=
    Fin.cons g (Fin.cons h (fun _ : Fin n => fun _ => 1))
  have eq (x : Fin (n+2) → ℝ) : g (x 0) * h (x 1) = ∏ i, f i (x i) := by
    simp [f,Fin.prod_univ_succ]
  simp_rw [eq]
  rw [volume_pi,strip,Measure.restrict_pi_pi,integral_fintype_prod_eq_prod]
  simp [Fin.prod_univ_succ,f,Real.volume_real_Ioo]
  ring

theorem strip_size (n : ℕ) {r : ℝ} (hr : 0 < r) :
    volume.real (strip n r) = (2*r) * 2 * 2^n := by
  have h := strip_integral n r (fun _ => 1) (fun _ => 1)
  simp only [setIntegral_const,smul_eq_mul,mul_one,Real.volume_real_Ioo] at h
  rw [h]
  rw [max_eq_left (by linarith),max_eq_left (by norm_num)]
  ring

theorem abs_integral : (∫ t in Ioo (-1:ℝ) 1, |t|) = 1 := by
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le (by norm_num)]
  rw [← intervalIntegral.integral_add_adjacent_intervals
    (continuous_abs.intervalIntegrable (-1:ℝ) 0)
    (continuous_abs.intervalIntegrable 0 1)]
  have h₁ : (∫ x in (-1:ℝ)..0, |x|) = ∫ x in (-1:ℝ)..0, -x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (-1:ℝ) ≤ 0)] at hx
    exact abs_of_nonpos hx.2
  have h₂ : (∫ x in (0:ℝ)..1, |x|) = ∫ x in (0:ℝ)..1, x := by
    apply intervalIntegral.integral_congr
    intro x hx
    rw [uIcc_of_le (by norm_num : (0:ℝ) ≤ 1)] at hx
    exact abs_of_nonneg hx.1
  rw [h₁,h₂,intervalIntegral.integral_neg,integral_id,integral_id]
  norm_num

end Elastic.Endpoint
end
