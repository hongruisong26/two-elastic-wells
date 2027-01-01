import ElasticIntegral

open MeasureTheory Filter Set Topology
open scoped NNReal ENNReal
noncomputable section
namespace Elastic.Locality

/-- No pointwise convergence or nested exceptional sets are assumed. -/
theorem identify {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y]
    {ν : Measure X} [IsFiniteMeasure ν] {T : Set X} (ht : MeasurableSet T)
    {H G : X → Y} {D : ℕ → X → Y} {L : ℝ≥0}
    (ih : Integrable H ν) (ig : Integrable G ν) (id : ∀ j, Integrable (D j) ν)
    (hd : Tendsto (fun j => ∫ x, ‖G x - D j x‖ ∂ν) atTop (𝓝 0))
    (a : ∀ δ : ℝ≥0, 0 < δ → ∃ A : ℝ, ∀ j : ℕ, ∃ S : Set X, MeasurableSet S ∧
      ν.real S ≤ A * (∫ x, ‖G x - D j x‖ ∂ν) ∧
      (∀ᵐ x ∂ν, x ∈ T → x ∉ S → ‖H x - D j x‖ ≤ (δ:ℝ) * L)) :
    ∀ᵐ x ∂ν, x ∈ T → H x = G x := by
  let u : X → ℝ := T.indicator (fun x => min ‖H x-G x‖ 1)
  have iu : Integrable u ν := ((ih.sub ig).norm.inf (integrable_const 1)).indicator ht
  have pos (x) : 0 ≤ u x :=
    indicator_nonneg (fun _ _ => le_min (norm_nonneg _) zero_le_one) _
  have step (δ : ℝ≥0) (hδ : 0 < δ) :
      (∫ x, u x ∂ν) ≤ ν.real univ * ((δ:ℝ) * L) := by
    obtain ⟨A,ha⟩ := a δ hδ
    have hl := (hd.add (hd.const_mul A)).const_add (ν.real univ * ((δ:ℝ) * L))
    rw [mul_zero,add_zero,add_zero] at hl
    apply ge_of_tendsto hl
    filter_upwards with j
    obtain ⟨S,hs,size,same⟩ := ha j
    have ie : Integrable (fun x => ‖G x - D j x‖) ν := (ig.sub (id j)).norm
    let b : ℝ := δ * (L:ℝ)
    have bp : 0 ≤ b := by unfold b; positivity
    have aux : (∫ x, u x ∂ν) ≤
        ∫ x, b + (‖G x - D j x‖ + S.indicator (fun _ => (1:ℝ)) x) ∂ν := by
      apply integral_mono_ae iu
        ((integrable_const b).add (ie.add ((integrable_const (1:ℝ)).indicator hs)))
      filter_upwards [same] with x hx
      simp only [Pi.add_apply]
      have hp := norm_nonneg (G x - D j x)
      by_cases h : x ∈ T
      · rw [show u x = min ‖H x-G x‖ 1 from indicator_of_mem h _]
        by_cases h' : x ∈ S
        · rw [indicator_of_mem h']
          exact (min_le_right ..).trans (by linarith)
        · rw [indicator_of_notMem h',add_zero]
          apply (min_le_left ..).trans
          have h1 : ‖H x - D j x‖ ≤ b := hx h h'
          simpa only [dist_eq_norm,norm_sub_rev (D j x) (G x)] using
            (dist_triangle (H x) (D j x) (G x)).trans
              (add_le_add_left (show dist (H x) (D j x) ≤ b by rwa [dist_eq_norm]) _)
      · rw [show u x = 0 from indicator_of_notMem h _]
        exact add_nonneg bp (add_nonneg hp (indicator_nonneg (fun _ _ => zero_le_one) _))
    have isum : Integrable (fun x => ‖G x - D j x‖ + S.indicator (fun _ => (1:ℝ)) x) ν :=
      ie.add ((integrable_const (1:ℝ)).indicator hs)
    rw [integral_add (integrable_const b) isum,
      integral_const,smul_eq_mul,integral_add ie ((integrable_const (1:ℝ)).indicator hs),
      integral_indicator_const 1 hs,smul_eq_mul,mul_one] at aux
    exact aux.trans (add_le_add le_rfl (add_le_add le_rfl size))
  have hz : (∫ x, u x ∂ν) ≤ 0 := by
    have h0 : Tendsto (fun r : ℝ => ν.real univ * (r * L)) (𝓝[>] 0) (𝓝 0) := by
      simpa using (tendsto_id.mono_left (nhdsWithin_le_nhds (s := Ioi (0:ℝ)) (a := 0))
        |>.mul_const (L:ℝ) |>.const_mul (ν.real univ))
    apply ge_of_tendsto h0
    filter_upwards [self_mem_nhdsWithin] with r hr
    exact step ⟨r,le_of_lt hr⟩ hr
  have heq := (integral_eq_zero_iff_of_nonneg pos iu).mp
    (le_antisymm hz (integral_nonneg pos))
  filter_upwards [heq] with x hx h
  change u x = 0 at hx
  rw [show u x = min ‖H x-G x‖ 1 from indicator_of_mem h _] at hx
  by_contra hn
  exact (ne_of_gt (lt_min (norm_pos_iff.mpr (sub_ne_zero.mpr hn)) zero_lt_one)) hx

end Elastic.Locality
end
