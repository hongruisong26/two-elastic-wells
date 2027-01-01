import ElasticSobolevRepresentative
import ElasticSelect

open MeasureTheory Metric Filter Topology Set Elastic.Sobolev
open scoped ENNReal NNReal
noncomputable section
namespace Elastic.Forward

theorem uniform_of_higher {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y]
    {μ : Measure X} [IsFiniteMeasure μ] {p : ℝ≥0∞} (hp : 1 < p)
    {G : ℕ → X → Y} (hm : ∀ j, AEStronglyMeasurable (G j) μ)
    (hb : (⨆ j, eLpNorm (G j) p μ) < ∞) : UniformIntegrable G 1 μ := by
  let C := ⨆ j, eLpNorm (G j) p μ
  let a := 1 / (1:ℝ≥0∞).toReal - 1 / p.toReal
  have ha : 0 < a := by
    simp only [a,ENNReal.toReal_one,div_one,one_div,sub_pos]
    by_cases h : p = ∞
    · simp [h]
    have ht := (ENNReal.toReal_lt_toReal ENNReal.one_ne_top h).mpr hp
    rw [ENNReal.toReal_one] at ht
    exact inv_lt_one_of_one_lt₀ ht
  have bound (j : ℕ) (s : Set X) : eLpNorm (G j) 1 (μ.restrict s) ≤ μ s ^ a * C := by
    apply (eLpNorm_le_eLpNorm_mul_rpow_measure_univ hp.le (hm j).restrict).trans
    rw [Measure.restrict_apply_univ,mul_comm]
    exact mul_le_mul_right (le_trans (eLpNorm_mono_measure _ Measure.restrict_le_self)
      (le_iSup (fun i => eLpNorm (G i) p μ) j)) _
  refine ⟨?_,?_⟩
  · rw [unifIntegrable_iff]
    intro ε hε
    have ht : Tendsto (fun x : ℝ≥0∞ => x ^ a * C) (𝓝 0) (𝓝 0) := by
      have h := (ENNReal.continuous_rpow_const (y := a)).continuousAt (x := 0)
      simpa [ENNReal.zero_rpow_of_pos ha] using
        ENNReal.Tendsto.mul_const (b := C) h (Or.inr hb.ne)
    obtain ⟨δ,hδ,h⟩ := ENNReal.nhds_zero_basis_Iic.mem_iff.mp (ENNReal.tendsto_nhds_zero.mp ht ε hε)
    exact ⟨δ,hδ,fun j s hs => (bound j s).trans (h hs)⟩
  · have htop : μ univ ^ a * C ≠ ∞ := ENNReal.mul_ne_top
      (ENNReal.rpow_ne_top_of_nonneg ha.le (measure_ne_top _ _)) hb.ne
    apply lt_of_le_of_lt _ (lt_top_iff_ne_top.mpr htop)
    apply iSup_le
    intro j
    simpa only [Measure.restrict_univ] using bound j univ

end Elastic.Forward
end
