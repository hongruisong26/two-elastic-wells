import ElasticYoung
import Mathlib.Topology.Compactness.Lindelof
import Mathlib.Topology.LocallyConstant.Basic
import Mathlib.MeasureTheory.Measure.OpenPos
import Mathlib.Topology.ContinuousMap.ZeroAtInfty
import Mathlib.Analysis.Normed.Module.FiniteDimension
import Mathlib.Tactic.Choose

/-! Passing from C₀ tests with spatial weights to patches, then gluing
independently obtained constant Dirac masses on a connected domain. -/
open MeasureTheory Filter Set
open scoped Topology
noncomputable section
namespace Elastic.Young
variable {X Y : Type*} [MeasurableSpace X] [MetricSpace Y] [MeasurableSpace Y]
    {μ : Measure X} {ν : X → Measure Y} {F : ℕ → X → Y}

/-- Integral formulation of C₀ generation against all integrable real spatial tests. -/
def GeneratesC0 (μ : Measure X) (F : ℕ → X → Y) (ν : X → Measure Y) : Prop :=
  ∀ (φ : ZeroAtInftyContinuousMap Y ℝ) (w : X → ℝ), Integrable w μ →
    Tendsto (fun j => ∫ x, w x * φ (F j x) ∂μ) atTop
      (𝓝 (∫ x, w x * (∫ y, φ y ∂ν x) ∂μ))

/-- Test by the indicator of a measurable subset of finite measure. -/
theorem GeneratesC0.restrict (h : GeneratesC0 μ F ν)
    {U : Set X} (hU : MeasurableSet U) (hfin : μ U ≠ ⊤) :
    Generates (μ.restrict U) F ν := by
  intro φ hc hs
  have hvan : Tendsto φ (cocompact Y) (𝓝 0) :=
    tendsto_const_nhds.congr'
      ((hasCompactSupport_iff_eventuallyEq.mp hs).filter_mono cocompact_le_coclosedCompact).symm
  let ψ : ZeroAtInftyContinuousMap Y ℝ := ⟨⟨φ, hc⟩, hvan⟩
  let w := U.indicator (fun _ => (1 : ℝ))
  have hw : Integrable w μ := (integrable_indicator_iff hU).mpr (integrableOn_const hfin)
  have he (g : X → ℝ) : (∫ x, w x * g x ∂μ) = ∫ x in U, g x ∂μ := by
    rw [← integral_indicator hU]
    apply integral_congr_ae
    filter_upwards with x
    by_cases hx : x ∈ U <;> simp [w, hx]
  have ht := h ψ w hw
  simp only [he] at ht
  exact ht

theorem GeneratesC0.generates [IsFiniteMeasure μ] (h : GeneratesC0 μ F ν) :
    Generates μ F ν := by
  simpa using h.restrict MeasurableSet.univ (measure_lt_top μ univ).ne

section Glue
variable [TopologicalSpace X] [ConnectedSpace X] [LindelofSpace X] [μ.IsOpenPosMeasure]

/-- This version works for arbitrary labels and allows any pointwise condition
on them. There is no global finiteness hypothesis on μ. -/
theorem glue_ae_constants {Z : Type*} (f : X → Z) (P : Z → Prop)
    (h : ∀ x : X, ∃ U : Set X, ∃ a : Z, IsOpen U ∧ x ∈ U ∧ P a ∧
      ∀ᵐ y ∂μ.restrict U, f y = a) :
    ∃ a, P a ∧ ∀ᵐ y ∂μ, f y = a := by
  choose U a ho hx hp he using h
  have hl : IsLocallyConstant a := by
    apply (IsLocallyConstant.iff_exists_open a).mpr
    intro x
    refine ⟨U x, ho x, hx x, ?_⟩
    intro y hy
    have hd := Measure.dense_of_ae
      ((ae_imp_of_ae_restrict (he x)).and (ae_imp_of_ae_restrict (he y)))
    obtain ⟨z, ⟨h₁, h₂⟩, hzx, hzy⟩ :=
      hd.inter_open_nonempty _ ((ho x).inter (ho y)) ⟨y, hy, hx y⟩
    exact (hzy h₂).symm.trans (hzx h₁)
  obtain ⟨x₀⟩ := (inferInstance : Nonempty X)
  refine ⟨a x₀, hp x₀, ?_⟩
  obtain ⟨s, hs⟩ := isLindelof_univ.indexed_countable_subcover U ho
    (fun x _ => mem_iUnion.mpr ⟨x, hx x⟩)
  have hu : (⋃ n, U (s n)) = univ := eq_univ_of_univ_subset hs
  have ha : ∀ᵐ y ∂μ.restrict (⋃ n, U (s n)), f y = a x₀ := by
    apply (ae_restrict_iUnion_iff _ _).mpr
    intro n
    rw [← hl.apply_eq_of_preconnectedSpace (s n) x₀]
    exact he (s n)
  simpa only [hu, Measure.restrict_univ] using ha

variable [BorelSpace Y] [ProperSpace Y] [∀ x, IsProbabilityMeasure (ν x)]

/-- Each patch may use its own generator, subsequence and limiting matrix.
The patch is a relatively open subset of the connected space X. -/
theorem global_dirac_of_local_generation (hm : Measurable ν)
    (h : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsFiniteMeasure (μ.restrict U) ∧
      ∃ (G : ℕ → X → Y) (a : Y) (s : ℕ → ℕ), GeneratesC0 (μ.restrict U) G ν ∧
        (∀ j, AEMeasurable (G j) (μ.restrict U)) ∧ StrictMono s ∧
        TendstoInMeasure (μ.restrict U) (fun j => G (s j)) atTop (fun _ => a)) :
    ∃ a : Y, ∀ᵐ y ∂μ, ν y = Measure.dirac a := by
  have hl (x : X) : ∃ U : Set X, ∃ ρ : Measure Y, IsOpen U ∧ x ∈ U ∧
      (∃ a : Y, ρ = Measure.dirac a) ∧ ∀ᵐ y ∂μ.restrict U, ν y = ρ := by
    obtain ⟨U, ho, hx, hfin, G, a, s, hg, hf, hs, ht⟩ := h x
    let _ := hfin
    exact ⟨U, Measure.dirac a, ho, hx, ⟨a, rfl⟩,
      hg.generates.dirac_of_subseq_inMeasure hm hf hs ht⟩
  obtain ⟨ρ, ⟨a, rfl⟩, ha⟩ := glue_ae_constants ν (fun ρ => ∃ a, ρ = Measure.dirac a) hl
  exact ⟨a, ha⟩

/- Retain the well membership when a single Dirac has been identified. -/
omit [TopologicalSpace X] [ConnectedSpace X] [LindelofSpace X] [μ.IsOpenPosMeasure] [ProperSpace Y]
    [∀ x, IsProbabilityMeasure (ν x)] in
theorem dirac_value_mem [NeZero μ] {a : Y} {K : Set Y}
    (ha : ∀ᵐ x ∂μ, ν x = Measure.dirac a)
    (hs : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν x, y ∈ K) : a ∈ K := by
  obtain ⟨x, hx, hk⟩ := (ha.and hs).exists
  rw [hx, ae_dirac_eq] at hk
  exact hk

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] [FiniteDimensional ℝ E]
    [MeasurableSpace E] [BorelSpace E] {law : X → Measure E}
    [∀ x, IsProbabilityMeasure (law x)]

/-- Finite-dimensional version including membership in the prescribed set K. -/
theorem global_dirac_mem_finiteDimensional (hm : Measurable law) {K : Set E}
    (hsupp : ∀ᵐ x ∂μ, ∀ᵐ y ∂law x, y ∈ K)
    (h : ∀ x : X, ∃ U : Set X, IsOpen U ∧ x ∈ U ∧ IsFiniteMeasure (μ.restrict U) ∧
      ∃ (G : ℕ → X → E) (a : E) (s : ℕ → ℕ), GeneratesC0 (μ.restrict U) G law ∧
        (∀ j, AEMeasurable (G j) (μ.restrict U)) ∧ StrictMono s ∧
        TendstoInMeasure (μ.restrict U) (fun j => G (s j)) atTop (fun _ => a)) :
    ∃ a ∈ K, ∀ᵐ y ∂μ, law y = Measure.dirac a := by
  let _ := FiniteDimensional.proper_real E
  obtain ⟨a, ha⟩ := global_dirac_of_local_generation hm h
  exact ⟨a, dirac_value_mem ha hsupp, ha⟩
end Glue
end Elastic.Young
