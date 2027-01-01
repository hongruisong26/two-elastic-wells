import ElasticRankPulse

/-! Uniform-continuity argument over the exact cells in the unit interval. -/
noncomputable section
namespace Elastic.Rank
open MeasureTheory Set Filter intervalIntegral
open scoped Topology
variable {θ : ℝ}

theorem pulse_continuous_test (h0 : 0 < θ) (h1 : θ < 1) (g : ℝ → ℝ)
    (hg : Continuous g) :
    Tendsto (fun j : ℕ => ∫ x in (0:ℝ)..1, pulse θ (j*x) * g x) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  obtain ⟨δ,hδ,hgδ⟩ := Metric.uniformContinuousOn_iff.mp
    (isCompact_Icc.uniformContinuousOn_of_continuous (s := Icc (0:ℝ) 1) hg.continuousOn)
    (ε/2) (by linarith)
  have ht : Tendsto (fun j : ℕ => (j:ℝ)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp tendsto_natCast_atTop_atTop
  filter_upwards [eventually_gt_atTop 0, ht.eventually (gt_mem_nhds hδ)] with j hj hδj
  have hj' : 0 < (j:ℝ) := by exact_mod_cast hj
  have hjp : 0 < (j:ℝ)⁻¹ := inv_pos.mpr hj'
  let u := fun k : ℕ => (k:ℝ) * (j:ℝ)⁻¹
  have hu0 : u 0 = 0 := by simp [u]
  have huj : u j = 1 := mul_inv_cancel₀ hj'.ne'
  have hus (k : ℕ) : u (k+1) = u k + (j:ℝ)⁻¹ := by simp [u,add_mul]
  have hum : Monotone u := by
    intro k l hkl
    exact mul_le_mul_of_nonneg_right (by exact_mod_cast hkl) hjp.le
  let f := fun x : ℝ => pulse θ (j*x) * g x
  have hf (a b : ℝ) : IntervalIntegrable f volume a b :=
    (pulse_integrable h0 h1 j a b).mul_continuousOn hg.continuousOn
  have hbound (k : ℕ) (hk : k < j) :
      ‖∫ x in u k..u (k+1), f x‖ ≤ ε/2 * (j:ℝ)⁻¹ := by
    have hcell : (∫ x in u k..u (k+1), pulse θ (j*x)) = 0 := by
      rw [hus, pulse_cell h0 h1 hj']
    have hd : (∫ x in u k..u (k+1), f x) =
        ∫ x in u k..u (k+1), (f x - pulse θ (j*x) * g (u k)) := by
      rw [intervalIntegral.integral_sub (hf _ _) ((pulse_integrable h0 h1 _ _ _).mul_const _),
        intervalIntegral.integral_mul_const, hcell, zero_mul, sub_zero]
    rw [hd]
    have hlen : |u (k+1) - u k| = (j:ℝ)⁻¹ := by rw [hus, add_sub_cancel_left, abs_of_pos hjp]
    have hle : u k ≤ u (k+1) := hum (Nat.le_succ k)
    have hbase : 0 ≤ u k := hu0 ▸ hum (Nat.zero_le k)
    have hend : u (k+1) ≤ 1 := huj ▸ hum (show k+1 ≤ j from hk)
    refine (intervalIntegral.norm_integral_le_of_norm_le_const (C := ε/2) ?_).trans
      (by rw [hlen])
    intro x hx
    rw [uIoc_of_le hle] at hx
    have hdist : dist x (u k) < δ := by
      rw [Real.dist_eq, abs_of_pos (sub_pos.mpr hx.1)]
      have hxx := hx.2
      rw [hus] at hxx
      exact (sub_le_iff_le_add'.mpr hxx).trans_lt hδj
    have hz := hgδ x ⟨hbase.trans hx.1.le,hx.2.trans hend⟩ (u k)
      ⟨hbase,hle.trans hend⟩ hdist
    rw [dist_eq_norm] at hz
    dsimp only [f]
    rw [← mul_sub, norm_mul]
    exact (mul_le_mul_of_nonneg_right (pulse_bound h0 h1 _) (norm_nonneg _)).trans
      (by rw [one_mul]; exact hz.le)
  have he := intervalIntegral.sum_integral_adjacent_intervals (a := u) (n := j)
      (fun k _ => hf (u k) (u (k+1)))
  rw [hu0,huj] at he
  rw [dist_zero_right]
  change ‖∫ x in (0:ℝ)..1, f x‖ < ε
  rw [← he]
  refine (norm_sum_le _ _).trans_lt ((Finset.sum_le_sum (fun k hk =>
    hbound k (Finset.mem_range.mp hk))).trans_lt ?_)
  rw [Finset.sum_const,Finset.card_range,nsmul_eq_mul,← mul_assoc,mul_comm (j:ℝ),
      mul_assoc,mul_inv_cancel₀ hj'.ne',mul_one]
  linarith

end Elastic.Rank
