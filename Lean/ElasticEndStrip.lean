import ElasticLayer

open MeasureTheory Metric Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
namespace Elastic.Endpoint
variable {n : ℕ}
local notation "X" => Fin (n+2) → ℝ
variable {ψ : ℝ → ℝ}

/-- The cube uses the sup norm. -/
theorem strip_norm_one {x : X} (hx : x ∈ strip n 1) : ‖x‖ ≤ 1 := by
  apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
  intro i
  rw [Real.norm_eq_abs]
  obtain ⟨ha,hb⟩ := strip_mem.mp hx
  cases i using Fin.cases with
  | zero => exact ha.le
  | succ i => exact (hb i).le

variable (n) in
theorem strip_finite_one : volume (strip n 1) ≠ ∞ := by
  have h : strip n 1 ⊆ closedBall (0 : X) 1 := fun x hx => by
    rw [mem_closedBall,dist_zero_right]
    exact strip_norm_one hx
  exact ((measure_mono h).trans_lt (isCompact_closedBall _ _).measure_lt_top).ne

theorem strip_integrable_one {Y : Type*} [NormedAddCommGroup Y] {f : (X) → Y}
    (hc : Continuous f) : IntegrableOn f (strip n 1) := by
  refine (hc.continuousOn.integrableOn_compact (isCompact_closedBall (0 : X) 1)).mono_set ?_
  intro x hx
  rw [mem_closedBall,dist_zero_right]
  exact strip_norm_one hx

theorem outside_layer (h : ContDiff ℝ 1 ψ) (hl : ∀ t, t ≤ -1 → ψ t = 0)
    (hr : ∀ t, 1 ≤ t → ψ t = 1) {t : ℝ} (ht : 1 ≤ |t|) :
    deriv ψ t = 0 := by
  have hd := h.continuous_deriv le_rfl
  rcases le_total t 0 with hneg | hpos
  · rw [abs_of_nonpos hneg] at ht
    have he : EqOn (deriv ψ) (fun _ => 0) (Iio (-1)) := by
      intro a ha
      have hh : ψ =ᶠ[𝓝 a] fun _ => 0 :=
        (eventually_lt_nhds (show a < -1 from ha)).mono fun x hx => hl x hx.le
      exact hh.deriv_eq.trans (deriv_const _ _)
    have hh := he.closure hd continuous_const
    rw [closure_Iio] at hh
    exact hh (show t ∈ Iic (-1) by rw [mem_Iic]; linarith)
  · rw [abs_of_nonneg hpos] at ht
    have he : EqOn (deriv ψ) (fun _ => 0) (Ioi 1) := by
      intro a ha
      have hh : ψ =ᶠ[𝓝 a] fun _ => 1 :=
        (eventually_gt_nhds (show 1 < a from ha)).mono fun x hx => hr x hx.le
      exact hh.deriv_eq.trans (deriv_const _ _)
    have hh := he.closure hd continuous_const
    rw [closure_Ioi] at hh
    exact hh (show t ∈ Ici 1 from ht)

end Elastic.Endpoint
