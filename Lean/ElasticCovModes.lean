import ElasticCovWeighted
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! Local uniform convergence and unweighted orthogonality suffice to
pass from individual homogeneous modes to the weighted ball inequality.
Only the polynomial expansion and its orthogonality are inputs. -/
noncomputable section
namespace Elastic.Covariance
open MeasureTheory Measure Metric Module Set Filter
open scoped RealInnerProductSpace Topology

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Y] [InnerProductSpace ℝ Y]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]
local notation "B" => ball (0:E) 1
local notation "nE" => finrank ℝ E

set_option maxHeartbeats 700000 in
theorem modes_energy {P : ℕ → E → Y} (hc : ∀ j, Continuous (P j))
    (r : ℝ) (ho : ∀ i j, i ≠ j → (∫ x in ball (0:E) r, ⟪P i x,P j x⟫ ∂μ) = 0)
    (n : ℕ) :
    (∫ x in ball (0:E) r, ‖∑ i ∈ Finset.range n, P i x‖ ^ 2 ∂μ) =
      ∑ i ∈ Finset.range n, ∫ x in ball (0:E) r, ‖P i x‖ ^ 2 ∂μ := by
  have hi (i j : ℕ) : IntegrableOn (fun x => ⟪P i x,P j x⟫) (ball (0:E) r) μ :=
    (((hc i).inner (hc j)).continuousOn.integrableOn_compact
      (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hk (i : ℕ) : IntegrableOn (fun x =>
      ∑ j ∈ Finset.range n, ⟪P i x,P j x⟫) (ball (0:E) r) μ :=
    integrable_finsetSum _ fun j _ => hi i j
  simp only [← real_inner_self_eq_norm_sq,sum_inner]
  simp only [inner_sum]
  rw [integral_finsetSum _ (fun i _ => hk i)]
  refine Finset.sum_congr rfl fun i his => ?_
  rw [integral_finsetSum _ (fun j _ => hi i j)]
  exact Finset.sum_eq_single_of_mem i his fun j _ h => ho i j h.symm

set_option maxHeartbeats 700000 in
theorem local_parseval {P : ℕ → E → Y} {F : E → Y} (hc : ∀ j, Continuous (P j))
    (r : ℝ) (hg : IntegrableOn (fun x => ‖F x‖ ^ 2) (ball (0:E) r) μ)
    (ho : ∀ i j, i ≠ j → (∫ x in ball (0:E) r, ⟪P i x,P j x⟫ ∂μ) = 0)
    (ht : TendstoUniformlyOn (fun n x => ∑ j ∈ Finset.range n, P j x) F atTop (ball (0:E) r)) :
    HasSum (fun j => ∫ x in ball (0:E) r, ‖P j x‖ ^ 2 ∂μ)
      (∫ x in ball (0:E) r, ‖F x‖ ^ 2 ∂μ) := by
  rw [hasSum_iff_tendsto_nat_of_nonneg (fun _ => integral_nonneg (fun _ => sq_nonneg _))]
  simp only [← modes_energy μ hc r ho]
  apply tendsto_integral_filter_of_dominated_convergence (fun x => 2 * (1 + ‖F x‖ ^ 2))
  · filter_upwards with n
    exact ((continuous_finsetSum _ fun j _ => hc j).norm.pow 2).aestronglyMeasurable
  · filter_upwards [Metric.tendstoUniformlyOn_iff.mp ht 1 zero_lt_one] with n hn
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    have h := hn x hx
    rw [dist_comm,dist_eq_norm] at h
    let v := ∑ j ∈ Finset.range n, P j x
    have hb : ‖v‖ ≤ 1 + ‖F x‖ := (norm_le_norm_sub_add v (F x)).trans
      (add_le_add_left h.le _)
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact (pow_le_pow_left₀ (norm_nonneg v) hb 2).trans (by nlinarith [sq_nonneg (1-‖F x‖)])
  · exact ((integrableOn_const measure_ball_lt_top.ne).add hg).const_mul _
  · filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    exact (ht.tendsto_at hx).norm.pow 2

/-- The exact gap from continuous homogeneous modes with no constant mode.
There are no hypotheses on the convergence at radius one. -/
theorem gap_of_orthogonal {F : E → Y} (hg : IntegrableOn (fun x => ‖F x‖ ^ 2) B μ)
    (P : ℕ → E → Y) (hc : ∀ j, Continuous (P j))
    (hp : ∀ j, ∀ r : ℝ, 0 < r → ∀ x, P j (r • x) = r ^ (j+1) • P j x)
    (ho : ∀ i j, i ≠ j → (∫ x in B, ⟪P i x,P j x⟫ ∂μ) = 0)
    (ht : ∀ r ∈ Ioo (0:ℝ) 1,
      TendstoUniformlyOn (fun n x => ∑ j ∈ Finset.range n, P j x) F atTop (ball (0:E) r)) :
    Elastic.Analysis.gapConst nE * (∫ x in B, ‖F x‖ ^ 2 ∂μ) ≤
      ∫ x in B, (‖x‖ ^ 2 - (nE:ℝ)/(nE+2)) * ‖F x‖ ^ 2 ∂μ := by
  apply gap_of_local_modes μ hg P hp
  intro r hr
  apply local_parseval μ hc r (hg.mono_set (ball_subset_ball hr.2.le)) _ (ht r hr)
  intro i j hij
  have hh (s : ℝ) (hs : 0 < s) (x : E) :
      ⟪P i (s • x),P j (s • x)⟫ = s ^ (i+1+(j+1)) * ⟪P i x,P j x⟫ := by
    rw [hp i s hs,hp j s hs,real_inner_smul_left,real_inner_smul_right,pow_add s (i+1) (j+1),mul_assoc]
  rw [homogeneous_mass μ hh hr.1,ho i j hij,mul_zero]

end Elastic.Covariance
