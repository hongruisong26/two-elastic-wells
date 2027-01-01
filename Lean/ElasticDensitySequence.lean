import ElasticDensityWeak
import ElasticDensityLimit

/-! One fixed sequence of contractions and kernels works simultaneously
for the maps and for their operator-valued weak gradients. -/
noncomputable section
namespace Elastic.Density
open MeasureTheory Metric Module Filter Set
open scoped Topology ENNReal NNReal

def ratio (j : ℕ) : ℝ := 1 - (1/2 : ℝ)^j / 2

theorem ratio_ge (j : ℕ) : 1/2 ≤ ratio j := by
  unfold ratio
  linarith [pow_le_one₀ (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num) (n := j)]

theorem ratio_pos (j : ℕ) : 0 < ratio j := by linarith [ratio_ge j]

theorem ratio_lt (j : ℕ) : ratio j < 1 :=
  sub_lt_self _ (by positivity)

theorem ratio_limit : Tendsto ratio atTop (𝓝 1) := by
  have ht := tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2:ℝ))
    (by norm_num) (by norm_num)
  simpa only [zero_div, sub_zero] using! (ht.div_const 2).const_sub 1

def radius (r : ℝ) (j : ℕ) : ℝ := (1 - ratio j)*r/2

theorem radius_pos {r : ℝ} (hr : 0 < r) (j : ℕ) : 0 < radius r j :=
  half_pos (mul_pos (sub_pos.mpr (ratio_lt j)) hr)

theorem radius_margin {r : ℝ} (hr : 0 < r) (j : ℕ) : radius r j + ratio j * r < r := by
  have hp := radius_pos hr j
  unfold radius at *
  linarith

theorem offset_limit (r : ℝ) :
    Tendsto (fun j => radius r j + (1 - ratio j)*r) atTop (𝓝 0) := by
  have ht := (ratio_limit.const_sub 1).mul_const r
  simpa only [sub_self, zero_mul, zero_div, add_zero] using! (ht.div_const 2).add ht

variable {E Y : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {a : E} {r : ℝ}

def mollify (a : E) {r : ℝ} (hr : 0 < r) (h : E → Y) (j : ℕ) (x : E) : Y :=
  (Kernel.choose E (radius_pos hr j)).op
    ((ball a r).indicator h) (shrink a (ratio j) x)

theorem mollify_continuous (hr : 0 < r) {h : E → Y}
    (ih : IntegrableOn h (ball a r)) (j : ℕ) : Continuous (mollify a hr h j) := by
  have hc := (Kernel.choose E (radius_pos hr j)).op_continuous
    (ih.integrable_indicator measurableSet_ball)
  exact hc.comp (show Continuous (shrink a (ratio j)) by unfold shrink; fun_prop)

theorem mollify_limit [CompleteSpace Y] (hr : 0 < r) {h : E → Y}
    (ih : IntegrableOn h (ball a r)) :
    Tendsto (fun j => ∫ x in ball a r, ‖h x - mollify a hr h j x‖) atTop (𝓝 0) := by
  have ht := tendsto_op (ih.integrable_indicator measurableSet_ball)
    (fun j => Kernel.choose E (radius_pos hr j)) ratio_ge (fun j => (ratio_lt j).le)
    (offset_limit r) a
  apply ht.congr'
  filter_upwards with j
  apply setIntegral_congr_fun measurableSet_ball
  intro x hx
  simp only [indicator_of_mem hx, mollify]

theorem mollify_scaled_limit [CompleteSpace Y] (hr : 0 < r) {h : E → Y}
    (ih : IntegrableOn h (ball a r)) :
    Tendsto (fun j => ∫ x in ball a r, ‖h x - ratio j • mollify a hr h j x‖)
      atTop (𝓝 0) := by
  have ht := ((ratio_limit.const_sub 1).mul_const (∫ x in ball a r, ‖h x‖)).add
    (mollify_limit hr ih)
  rw [sub_self, zero_mul, zero_add] at ht
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
  intro j
  let k := mollify a hr h j
  have ik : IntegrableOn k (ball a r) :=
    ((mollify_continuous hr ih j).continuousOn.integrableOn_compact
      (isCompact_closedBall a r)).mono_set ball_subset_closedBall
  have ie : IntegrableOn (fun x => ‖h x - k x‖) (ball a r) := (ih.sub ik).norm
  dsimp only
  rw [← integral_const_mul, ← integral_add (ih.norm.const_mul _) ie]
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    ((ih.norm.const_mul _).add ie)
  filter_upwards with x
  change ‖h x - ratio j • k x‖ ≤ (1-ratio j) * ‖h x‖ + ‖h x - k x‖
  have he : h x - ratio j • k x =
      (1 - ratio j) • h x + ratio j • (h x - k x) := by
    rw [sub_smul, one_smul, smul_sub]
    abel
  rw [he]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul, norm_smul, Real.norm_of_nonneg (sub_nonneg.mpr (ratio_lt j).le),
    Real.norm_of_nonneg (ratio_pos j).le]
  exact add_le_add le_rfl (mul_le_of_le_one_left (norm_nonneg _) (ratio_lt j).le)

end Elastic.Density
