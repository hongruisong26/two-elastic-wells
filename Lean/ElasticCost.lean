import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.SpecialFunctions.Pow.Continuity
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open MeasureTheory
namespace Elastic.Cost
noncomputable section

/-- Combine the two weighted estimates using pointwise frame coverage. -/
theorem combine {X ι : Type*} [MeasurableSpace X] [Fintype ι] {μ : Measure X}
    {χ w d : X → ℝ} {P : ι → X → ℝ} {b C E G : ℝ}
    (hb : 0 < b)
    (hχ : Integrable χ μ) (hw : Integrable (fun x => w x * χ x) μ)
    (hp : ∀ i, Integrable (fun x => P i x * χ x) μ)
    (pos : ∀ᵐ x ∂μ, 0 ≤ χ x)
    (frame : ∀ᵐ x ∂μ, b*w x ≤ ∑ i, P i x)
    (inner : (∫ x, (1-w x)*χ x ∂μ) ≤ C*((∫ x, d x ∂μ)+E))
    (outer : ∀ i, (∫ x, P i x*χ x ∂μ) ≤ C*((∫ x, d x ∂μ)+G)) :
    (∫ x, χ x ∂μ) ≤ C*((∫ x, d x ∂μ)+E) +
      (Fintype.card ι:ℝ) * (C*((∫ x, d x ∂μ)+G)) / b := by
  have hi : (∫ x, χ x ∂μ) - (∫ x, w x*χ x ∂μ) ≤ C*((∫ x, d x ∂μ)+E) := by
    rw [← integral_sub hχ hw]
    simpa only [sub_mul, one_mul] using inner
  have ho : (∫ x, w x*χ x ∂μ) ≤
      (Fintype.card ι:ℝ) * (C*((∫ x, d x ∂μ)+G)) / b := by
    apply (le_div_iff₀ hb).2
    rw [mul_comm, ← integral_const_mul]
    calc
      _ ≤ ∫ x, ∑ i, P i x*χ x ∂μ := by
        apply integral_mono_ae (hw.const_mul b) (integrable_finsetSum _ (fun i _ => hp i))
        filter_upwards [pos,frame] with x hx h
        rw [← Finset.sum_mul, ← mul_assoc]
        exact mul_le_mul_of_nonneg_right h hx
      _ = ∑ i, ∫ x, P i x*χ x ∂μ := integral_finsetSum _ (fun i _ => hp i)
      _ ≤ ∑ _i : ι, C*((∫ x, d x ∂μ)+G) := Finset.sum_le_sum (fun i _ => outer i)
      _ = _ := by simp
  linarith only [hi,ho]

/-- From (6) for all k to a single positive threshold. -/
theorem absorb {C γ : ℝ} (hc : 1 ≤ C) (hg : 0 < γ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ m D : ℝ, 0 ≤ m → 0 ≤ D → m ≤ ε →
      (∀ k : ℕ, 0 < k → m ≤ C*(D+(m+D)/k+k*(m+D)^(1+γ))) →
      m ≤ 2*C*D := by
  have hc' : 0 < C := by linarith
  obtain ⟨k,hk⟩ := exists_nat_gt (8*C)
  have hk' : 0 < (k:ℝ) := by linarith
  have hn : 0 < k := by exact_mod_cast hk'
  let t := 1/(8*C*k)
  have ht : 0 < t := by unfold t; positivity
  refine ⟨t^γ⁻¹/2, by positivity, ?_⟩
  intro m D hm hd hsmall h
  by_cases easy : m ≤ D
  · nlinarith
  have s0 : 0 < m+D := by linarith
  have sm : m+D ≤ 2*m := by linarith
  have sγ : (m+D)^γ ≤ t := by
    calc
      _ ≤ (t^γ⁻¹)^γ := Real.rpow_le_rpow s0.le (by linarith) hg.le
      _ = t := Real.rpow_inv_rpow ht.le hg.ne'
  have h1 : C*((m+D)/k) ≤ m/4 := by
    rw [← mul_div_assoc]
    apply (div_le_iff₀ hk').2
    linarith only [mul_le_mul_of_nonneg_left sm hc'.le,
      mul_le_mul_of_nonneg_left hk.le hm]
  have h2 : C*(k*(m+D)^(1+γ)) ≤ m/4 := by
    rw [Real.rpow_add_of_nonneg s0.le (by norm_num : (0:ℝ) ≤ 1) hg.le, Real.rpow_one]
    have eq : (8*C*k)*t = 1 := mul_div_cancel₀ _ (by positivity)
    have h3 := mul_le_mul_of_nonneg_left sγ (by positivity : 0 ≤ 8*C*k)
    have h4 := mul_le_mul_of_nonneg_left (h3.trans_eq eq) s0.le
    linarith only [sm, h4]
  linarith only [h k hn, h1,h2]

/-- The new distance need not be less than the new fraction. -/
theorem relabel {ε A B L : ℝ} (he : 0 < ε) (ha : 0 ≤ A) (hb : 0 ≤ B) (hl : 0 ≤ L) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ m D : ℝ, 0 ≤ m → 0 ≤ D → m ≤ δ →
      (D < m → ∃ m' D' : ℝ, |m'-m| ≤ A*D ∧ D' ≤ B*D ∧
        (m' ≤ ε → m' ≤ L*D')) → m ≤ C*D := by
  refine ⟨ε/(1+A), 1+A+L*B, by positivity, by positivity, ?_⟩
  intro m D _ hd hsmall H
  have low : 0 ≤ A*D := mul_nonneg ha hd
  have high : 0 ≤ L*B*D := by positivity
  by_cases h : D < m
  · obtain ⟨m',D',err,bd,ctrl⟩ := H h
    have hm : m' ≤ ε := by
      have aux := (le_div_iff₀ (by positivity : 0 < 1+A)).1 hsmall
      linarith only [aux,(abs_le.mp err).2,mul_le_mul_of_nonneg_left h.le ha]
    linarith only [hd,(abs_le.mp err).1,ctrl hm,mul_le_mul_of_nonneg_left bd hl]
  · linarith
end
end Elastic.Cost
