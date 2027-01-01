import ElasticCovModes
import Mathlib.MeasureTheory.Integral.Average

/-! A conditional ball version of the radial moment bound with explicit
weight and gap, for Haar measure normalized to give the ball mass one. Harmonic decomposition, the cubic
weak test and orthogonality of the homogeneous modes remain inputs. -/
noncomputable section
namespace Elastic.Covariance
open MeasureTheory Measure Metric Module Set Filter Elastic.Analysis
open scoped RealInnerProductSpace Topology

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y] [CompleteSpace Y]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]
local notation "B" => ball (0:E) 1
local notation "nE" => finrank ℝ E
local notation "qB" => (fun x : E => ‖x‖ ^ 2 - (nE:ℝ)/(nE+2))
local notation "lB" => gapConst nE

set_option maxHeartbeats 700000 in
theorem moment_from_modes (hmass : μ B = 1) {F K G R : E → Y} {A : Y}
    (hf : MemLp F 2 (μ.restrict B)) (hk : MemLp K 2 (μ.restrict B))
    (hg : MemLp G 2 (μ.restrict B)) (hr : MemLp R 2 (μ.restrict B))
    (split : ∀ᵐ x ∂μ.restrict B, F x - A = G x + R x)
    (orth : (∫ x in B, ⟪G x, R x⟫ ∂μ) = 0)
    (test : (∫ x in B, ⟪K x - R x, R x⟫ ∂μ) = 0)
    (cubic : ‖∫ x in B, qB x • F x ∂μ‖ ≤ ∫ x in B, ‖K x‖ ∂μ)
    (P : ℕ → E → Y) (hc : ∀ j, Continuous (P j))
    (hp : ∀ j, ∀ r : ℝ, 0 < r → ∀ x, P j (r • x) = r ^ (j+1) • P j x)
    (ho : ∀ i j, i ≠ j → (∫ x in B, ⟪P i x,P j x⟫ ∂μ) = 0)
    (ht : ∀ r ∈ Ioo (0:ℝ) 1,
      TendstoUniformlyOn (fun n x => ∑ j ∈ Finset.range n, P j x) G atTop (ball (0:E) r)) :
    lB / 2 * (⨍ x in B, ‖F x - A‖ ^ 2 ∂μ) ≤
      (⨍ x in B, qB x * ‖F x‖ ^ 2 ∂μ) + 2 * ‖A‖ * (⨍ x in B, ‖K x‖ ∂μ) +
      (1 + 2 / lB + lB / 2) * (⨍ x in B, ‖K x‖ ^ 2 ∂μ) := by
  let : IsProbabilityMeasure (μ.restrict B) := ⟨by rw [Measure.restrict_apply_univ,hmass]⟩
  have hi : IntegrableOn qB B μ :=
    ((by fun_prop : Continuous qB).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hb : ∀ᵐ x ∂μ.restrict B, ‖qB x‖ ≤ 1 := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [mem_ball,dist_zero_right] at hx
    rw [Real.norm_eq_abs,abs_le]
    have h1 : (nE:ℝ)/(nE+2) ≤ 1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    have h0 : 0 ≤ (nE:ℝ)/(nE+2) := by positivity
    exact ⟨by linarith [sq_nonneg ‖x‖], by linarith [pow_le_one₀ (norm_nonneg x) hx.le (n:=2)]⟩
  have hic : IntegrableOn (fun x => ‖G x‖ ^ 2) B μ :=
    MemLp.integrable_norm_pow' (p := 2) (by simpa using hg)
  have h := moment_bound (gapConst_pos nE) hf hk hg hr hi hb (centered_weight μ)
    split orth test cubic (gap_of_orthogonal μ hic P hc hp ho ht)
  have hm : μ.real B = 1 := by rw [measureReal_def,hmass,ENNReal.toReal_one]
  simpa only [setAverage_eq,hm,inv_one,one_smul] using h

end Elastic.Covariance
