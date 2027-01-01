import ElasticEnd
import Mathlib.Analysis.SpecialFunctions.SmoothTransition

open MeasureTheory Metric Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
namespace Elastic.Endpoint
variable {n : ℕ}
local notation "X" => Fin (n+2) → ℝ
variable {ψ : ℝ → ℝ}

/-- A concrete cutoff satisfying every hypothesis of the layer estimates. -/
theorem smooth_cutoff :
    ContDiff ℝ 1 Real.smoothTransition ∧
    (∀ t, Real.smoothTransition t ∈ Icc (0:ℝ) 1) ∧
    (∀ t, t ≤ -1 → Real.smoothTransition t = 0) ∧
    (∀ t, 1 ≤ t → Real.smoothTransition t = 1) :=
  ⟨Real.smoothTransition.contDiff (n := 1),
    fun t => ⟨Real.smoothTransition.nonneg t,Real.smoothTransition.le_one t⟩,
    fun _ ht => Real.smoothTransition.zero_of_nonpos (by linarith),
    fun _ ht => Real.smoothTransition.one_of_one_le ht⟩

/-- Uniform bound on the maps as well as their gradients. -/
theorem layer_value_le (hb : ∀ t, ψ t ∈ Icc (0:ℝ) 1) (s : ℝ)
    {x : X} (hx : x ∈ strip n 1) : ‖layer ψ s x‖ ≤ 1 := by
  rw [layer,norm_smul,Real.norm_eq_abs]
  have hm : |1 - ψ (s * x 0) / 2| ≤ 1 := by
    rw [abs_le]
    constructor <;> linarith [(hb (s*x 0)).1,(hb (s*x 0)).2]
  exact (mul_le_of_le_one_left (norm_nonneg _) hm).trans (strip_norm_one hx)

variable (n) in
theorem layer_smooth_example :
    ∃ C : ℝ, 0 < C ∧
    (∀ j : ℕ, ContDiff ℝ 1 (layer Real.smoothTransition ((j:ℝ)+1) : (X) → (X)) ∧
      (∀ x ∈ strip n 1, ‖layer Real.smoothTransition ((j:ℝ)+1) x‖ ≤ 1) ∧
      IntegrableOn (fderiv ℝ (layer Real.smoothTransition ((j:ℝ)+1))) (strip n 1) ∧
      (∫ x in strip n 1, ‖fderiv ℝ (layer Real.smoothTransition ((j:ℝ)+1)) x‖) ≤ C) ∧
    (∀ᵐ x : X ∂volume, ∀ᶠ j : ℕ in atTop,
      fderiv ℝ (layer Real.smoothTransition ((j:ℝ)+1)) x =
        if x 0 < 0 then ContinuousLinearMap.id ℝ (X)
        else (1/2:ℝ) • ContinuousLinearMap.id ℝ (X)) := by
  obtain ⟨h,hb,hl,hr⟩ := smooth_cutoff
  obtain ⟨C,hC,hu⟩ := layer_l1_sequence n h hb hl hr
  exact ⟨C,hC,fun j => ⟨layer_C1 h _,fun _ hx => layer_value_le hb _ hx,hu j⟩,
    layer_ae_eventual n h hl hr⟩

end Elastic.Endpoint
