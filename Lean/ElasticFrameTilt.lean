import ElasticRankCompact
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.FieldSimp

open Metric Module Filter
open scoped RealInnerProductSpace Topology
noncomputable section
namespace Elastic.Frame
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-- Two orthonormal columns with simultaneous contraction for every map in K. -/
def Good (K : Set (E →L[ℝ] E)) (τ : ℝ) (z : E × E) : Prop :=
  ‖z.1‖ = 1 ∧ ‖z.2‖ = 1 ∧ ⟪z.1, z.2⟫ = 0 ∧
    ∀ A ∈ K, ∀ s t : ℝ, ‖A (s • z.1 + t • z.2)‖ ≤ (1 - τ) * ‖s • z.1 + t • z.2‖

def weight (z : E × E) (x : E) := ⟪x, z.1⟫ ^ 2 + ⟪x, z.2⟫ ^ 2

theorem weight_nonneg (z : E × E) (x : E) : 0 ≤ weight z x :=
  add_nonneg (sq_nonneg _) (sq_nonneg _)

theorem weight_continuous (z : E × E) : Continuous (weight z) := by
  unfold weight
  fun_prop

theorem weight_smul (z : E × E) (x : E) (c : ℝ) : weight z (c • x) = c ^ 2 * weight z x := by
  simp only [weight, real_inner_smul_left]
  ring

theorem pair_norm_sq {e f : E} (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hef : ⟪e,f⟫ = 0)
    (s t : ℝ) : ‖s • e + t • f‖ ^ 2 = s ^ 2 + t ^ 2 := by
  rw [norm_add_sq_real, real_inner_smul_left, real_inner_smul_right, hef, norm_smul, norm_smul,
    he, hf, Real.norm_eq_abs, Real.norm_eq_abs, mul_one, mul_one, sq_abs, sq_abs]
  ring

/-- Stability of the common gap when the first column changes by a small amount. -/
theorem tilt_good {K : Set (E →L[ℝ] E)} {σ M : ℝ}
    {e f w : E} (h : Good K σ (e,f)) (hM : ∀ A ∈ K, ‖A‖ ≤ M)
    (hw : ‖w‖ = 1) (hwf : ⟪w,f⟫ = 0) (close : M * ‖w-e‖ ≤ σ/2) :
    Good K (σ/2) (w,f) := by
  rcases h with ⟨he,hf,hef,hg⟩
  refine ⟨hw,hf,hwf,?_⟩
  intro A hA s t
  change ‖A (s • w + t • f)‖ ≤ (1 - σ/2) * ‖s • w + t • f‖
  have heq : ‖s • e + t • f‖ = ‖s • w + t • f‖ := by
    apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [pair_norm_sq he hf hef, pair_norm_sq hw hf hwf]
  have hs : |s| ≤ ‖s • w + t • f‖ := by
    apply (sq_le_sq₀ (abs_nonneg _) (norm_nonneg _)).mp
    rw [sq_abs, pair_norm_sq hw hf hwf]
    exact le_add_of_nonneg_right (sq_nonneg _)
  have herr : ‖A (s • (w-e))‖ ≤ σ/2 * ‖s • w + t • f‖ := by
    refine (A.le_of_opNorm_le (hM A hA) _).trans ?_
    rw [norm_smul, Real.norm_eq_abs, mul_comm |s|, ← mul_assoc]
    exact mul_le_mul close hs (abs_nonneg _) ((mul_nonneg
      ((norm_nonneg A).trans (hM A hA)) (norm_nonneg _)).trans close)
  have h0 : ‖A (s • e + t • f)‖ ≤ (1-σ) * ‖s • e + t • f‖ := hg A hA s t
  rw [heq] at h0
  have hsum := norm_add_le (A (s • e + t • f)) (A (s • (w-e)))
  rw [← map_add, show s • e + t • f + s • (w-e) = s • w + t • f by
      rw [smul_sub]; abel] at hsum
  linarith

def tilt (e x : E) (t : ℝ) := ‖e + t • x‖⁻¹ • (e + t • x)

theorem tilt_exists {e f x : E} (he : ‖e‖ = 1) (hef : ⟪e,f⟫ = 0)
    (hx : ‖x‖ = 1) (hxe : ⟪x,e⟫ = 0) (hxf : ⟪x,f⟫ = 0)
    (M σ : ℝ) (hσ : 0 < σ) :
    ∃ w : E, ‖w‖ = 1 ∧ ⟪w,f⟫ = 0 ∧ M * ‖w-e‖ ≤ σ/2 ∧ 0 < weight (w,f) x := by
  have hc : ContinuousAt (fun t : ℝ => e + t • x) 0 := by fun_prop
  have ht : ContinuousAt (tilt e x) 0 :=
    (hc.norm.inv₀ (by simp [he])).smul hc
  have h₀ : tilt e x 0 = e := by simp [tilt, he]
  have hsmall : ∀ᶠ t : ℝ in 𝓝 0, M * ‖tilt e x t - e‖ < σ / 2 :=
    (continuousAt_const.mul (ht.sub continuousAt_const).norm).eventually_lt continuousAt_const
      (by simpa [h₀] using half_pos hσ)
  have hpos : ∀ᶠ t : ℝ in 𝓝[>] 0, 0 < t := self_mem_nhdsWithin
  obtain ⟨t,hc',ht'⟩ := ((hsmall.filter_mono nhdsWithin_le_nhds).and hpos).exists
  have hi : ⟪x, e + t • x⟫ = t := by
    rw [inner_add_right, real_inner_smul_right, real_inner_self_eq_norm_sq, hx, hxe]
    ring
  have hp : 0 < ‖e + t • x‖ := by
    rw [norm_pos_iff]
    intro hzero
    rw [hzero, inner_zero_right] at hi
    exact ht'.ne hi
  refine ⟨tilt e x t, ?_, ?_, hc'.le, ?_⟩
  · rw [tilt, norm_smul, Real.norm_eq_abs, abs_of_pos (by positivity), inv_mul_cancel₀ hp.ne']
  · rw [tilt, real_inner_smul_left, inner_add_left, real_inner_smul_left, hef, hxf]
    ring
  · change 0 < ⟪x, tilt e x t⟫ ^ 2 + ⟪x,f⟫ ^ 2
    rw [tilt, real_inner_smul_right, hi]
    positivity

theorem detect {K : Set (E →L[ℝ] E)} {σ M : ℝ} {e f : E}
    (h : Good K σ (e,f)) (hσ : 0 < σ) (hM : ∀ A ∈ K, ‖A‖ ≤ M)
    {x : E} (hx : ‖x‖ = 1) :
    ∃ w : E, Good K (σ/2) (w,f) ∧ 0 < weight (w,f) x := by
  by_cases h0 : 0 < weight (e,f) x
  · exact ⟨e, tilt_good h hM h.1 h.2.2.1 (by simp; positivity), h0⟩
  have hh : ⟪x,e⟫ ^ 2 + ⟪x,f⟫ ^ 2 ≤ 0 := le_of_not_gt h0
  have hxe : ⟪x,e⟫ = 0 := by nlinarith [sq_nonneg ⟪x,f⟫]
  have hxf : ⟪x,f⟫ = 0 := by nlinarith [sq_nonneg ⟪x,e⟫]
  obtain ⟨w,hw,hwf,hclose,hwx⟩ := tilt_exists h.1 h.2.2.1 hx hxe hxf M σ hσ
  exact ⟨w,tilt_good h hM hw hwf hclose,hwx⟩

end Elastic.Frame
