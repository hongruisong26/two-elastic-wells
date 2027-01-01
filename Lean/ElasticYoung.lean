import Mathlib.MeasureTheory.Integral.DominatedConvergence
import Mathlib.MeasureTheory.Function.ConvergenceInMeasure
import Mathlib.MeasureTheory.Measure.GiryMonad
import Mathlib.Topology.MetricSpace.HausdorffDistance
import Mathlib.Topology.MetricSpace.ProperSpace
import Mathlib.Tactic.Linarith

/-!
The last identification in Theorem 1 and the compact-set test preceding it.
The base measure is finite, not necessarily normalized. The target can be
any proper metric space with its Borel sigma-algebra. We only need the
integrated generation property for continuous compactly supported tests.
-/

open MeasureTheory Filter Metric
open scoped Topology

noncomputable section
namespace Elastic.Young

variable {X Y : Type*} [MeasurableSpace X] [MetricSpace Y]

/-- Equals the positive part of one minus the distance to a nonempty set. -/
def tent (K : Set Y) (y : Y) : ℝ := 1 - min 1 (infDist y K)

theorem tent_continuous (K : Set Y) : Continuous (tent K) := by
  have h1 : Continuous (fun _ : Y => (1 : ℝ)) := continuous_const
  exact h1.sub (h1.min (continuous_infDist_pt K))

theorem tent_nonneg (K : Set Y) (y : Y) : 0 ≤ tent K y :=
  sub_nonneg.mpr (min_le_left _ _)

theorem tent_le (K : Set Y) (y : Y) : tent K y ≤ 1 :=
  sub_le_self _ (le_min zero_le_one infDist_nonneg)

theorem tent_norm_le (K : Set Y) (y : Y) : ‖tent K y‖ ≤ 1 := by
  rw [Real.norm_eq_abs, abs_of_nonneg (tent_nonneg K y)]
  exact tent_le K y

theorem tent_one {K : Set Y} {y : Y} (hy : y ∈ K) : tent K y = 1 := by
  simp [tent, infDist_zero_of_mem hy]

theorem tent_singleton_one_iff (a y : Y) : tent {a} y = 1 ↔ y = a := by
  constructor
  · intro h
    rw [tent, infDist_singleton] at h
    by_cases h' : dist y a ≤ 1
    · rw [min_eq_right h'] at h
      exact dist_eq_zero.mp (by linarith)
    · rw [min_eq_left (le_of_not_ge h')] at h
      linarith
  · rintro rfl
    exact tent_one (Set.mem_singleton _)

theorem tent_compact [ProperSpace Y] {K : Set Y} (hc : IsCompact K) (hne : K.Nonempty) :
    HasCompactSupport (tent K) := by
  let a := hne.some
  obtain ⟨r, hr⟩ := hc.isBounded.subset_closedBall a
  apply HasCompactSupport.intro (isCompact_closedBall a (1 + r))
  intro y hy
  obtain ⟨z, hz, hdist⟩ := hc.exists_infDist_eq_dist hne y
  have hza := mem_closedBall.mp (hr hz)
  have hya : ¬dist y a ≤ 1 + r := hy
  have h1 : 1 ≤ infDist y K := by
    rw [hdist]
    linarith [dist_triangle y z a]
  rw [tent, min_eq_left h1, sub_self]

variable [MeasurableSpace Y] [BorelSpace Y]

/-- Only the spatial test 1 is used, and only the subclass C_c of C₀ is needed. -/
def Generates (μ : Measure X) (F : ℕ → X → Y) (ν : X → Measure Y) : Prop :=
  ∀ φ : Y → ℝ, Continuous φ → HasCompactSupport φ →
    Tendsto (fun j => ∫ x, φ (F j x) ∂μ) atTop
      (𝓝 (∫ x, (∫ y, φ y ∂ν x) ∂μ))

theorem tent_integrable (K : Set Y) (ρ : Measure Y) [IsFiniteMeasure ρ] :
    Integrable (tent K) ρ :=
  (integrable_const (1 : ℝ)).mono' (tent_continuous K).measurable.aestronglyMeasurable
    (Eventually.of_forall (tent_norm_le K))

theorem measurable_mean_tent (K : Set Y) {ν : X → Measure Y} (hm : Measurable ν) :
    Measurable (fun x => ∫ y, tent K y ∂ν x) := by
  have h (x : X) : (∫ y, tent K y ∂ν x) =
      (∫⁻ y, ENNReal.ofReal (tent K y) ∂ν x).toReal :=
    integral_eq_lintegral_of_nonneg_ae (Eventually.of_forall (tent_nonneg K))
      (tent_continuous K).measurable.aestronglyMeasurable
  simp only [h]
  exact ((Measure.measurable_lintegral (tent_continuous K).measurable.ennreal_ofReal).comp
    hm).ennreal_toReal

/-- A single peaked test detects a point mass. -/
theorem dirac_of_mean_tent_one {ρ : Measure Y} [IsProbabilityMeasure ρ] {a : Y}
    (h : (∫ y, tent {a} y ∂ρ) = 1) : ρ = Measure.dirac a := by
  have he : tent {a} =ᵐ[ρ] (fun _ => (1 : ℝ)) :=
    (integral_eq_iff_of_ae_le (tent_integrable _ ρ) (integrable_const _)
      (Eventually.of_forall (tent_le _))).mp (by simpa using h)
  have hid : id =ᵐ[ρ] (fun _ => a) := by
    filter_upwards [he] with y hy
    exact (tent_singleton_one_iff a y).mp hy
  simpa only [Measure.map_id, Measure.map_const, measure_univ, one_smul] using
    Measure.map_congr hid

variable {μ : Measure X} [IsFiniteMeasure μ] {F : ℕ → X → Y} {ν : X → Measure Y}

theorem dirac_of_integrated_tent [∀ x, IsProbabilityMeasure (ν x)]
    (hm : Measurable ν) {a : Y}
    (h : (∫ x, (∫ y, tent {a} y ∂ν x) ∂μ) = ∫ _ : X, (1 : ℝ) ∂μ) :
    ∀ᵐ x ∂μ, ν x = Measure.dirac a := by
  let g (x : X) := ∫ y, tent {a} y ∂ν x
  have hlo (x : X) : 0 ≤ g x := integral_nonneg (tent_nonneg {a})
  have hhi (x : X) : g x ≤ 1 := by
    have ht := integral_mono (tent_integrable {a} (ν x))
      (integrable_const (1 : ℝ)) (tent_le {a})
    simpa [g] using ht
  have hi : Integrable g μ := by
    refine (integrable_const (1 : ℝ)).mono'
      (measurable_mean_tent {a} hm).aestronglyMeasurable ?_
    filter_upwards with x
    rw [Real.norm_eq_abs, abs_of_nonneg (hlo x)]
    exact hhi x
  have he : g =ᵐ[μ] (fun _ => (1 : ℝ)) :=
    (integral_eq_iff_of_ae_le hi (integrable_const _) (Eventually.of_forall hhi)).mp h
  filter_upwards [he] with x hx
  exact dirac_of_mean_tent_one hx

variable [ProperSpace Y] [∀ x, IsProbabilityMeasure (ν x)]

/-- Identification from an a.e. convergent subsequence.
No common exceptional set for an uncountable test family is needed. -/
theorem Generates.dirac_of_subseq_ae (h : Generates μ F ν) (hm : Measurable ν)
    (hf : ∀ j, AEMeasurable (F j) μ) {a : Y} {s : ℕ → ℕ} (hs : StrictMono s)
    (hlim : ∀ᵐ x ∂μ, Tendsto (fun j => F (s j) x) atTop (𝓝 a)) :
    ∀ᵐ x ∂μ, ν x = Measure.dirac a := by
  apply dirac_of_integrated_tent hm
  apply tendsto_nhds_unique
    ((h (tent {a}) (tent_continuous _) (tent_compact isCompact_singleton
      (Set.singleton_nonempty a))).comp hs.tendsto_atTop)
  refine tendsto_integral_of_dominated_convergence (F := fun j x => tent {a} (F (s j) x))
    (f := fun _ => (1 : ℝ)) (fun _ => 1)
    (fun j => ((tent_continuous {a}).measurable.comp_aemeasurable
      (hf (s j))).aestronglyMeasurable) (integrable_const _) ?_ ?_
  · exact fun j => Eventually.of_forall fun x => tent_norm_le _ _
  · filter_upwards [hlim] with x hx
    have ht := ((tent_continuous {a}).tendsto a).comp hx
    rw [tent_one (Set.mem_singleton a)] at ht
    exact ht

/-- Identification directly from a subsequence converging in measure. -/
theorem Generates.dirac_of_subseq_inMeasure (h : Generates μ F ν) (hm : Measurable ν)
    (hf : ∀ j, AEMeasurable (F j) μ) {a : Y} {s : ℕ → ℕ} (hs : StrictMono s)
    (hlim : TendstoInMeasure μ (fun j => F (s j)) atTop (fun _ => a)) :
    ∀ᵐ x ∂μ, ν x = Measure.dirac a := by
  obtain ⟨t, ht, he⟩ := hlim.exists_seq_tendsto_ae
  exact h.dirac_of_subseq_ae hm hf (hs.comp ht) he

/-- Compact-set support implies convergence of the integral of the truncated
distance for the entire generating sequence. No uniform integrability is needed. -/
theorem Generates.truncated_distance (h : Generates μ F ν)
    (hf : ∀ j, AEMeasurable (F j) μ) {K : Set Y} (hc : IsCompact K) (hne : K.Nonempty)
    (hs : ∀ᵐ x ∂μ, ∀ᵐ y ∂ν x, y ∈ K) :
    Tendsto (fun j => ∫ x, min 1 (infDist (F j x) K) ∂μ) atTop (𝓝 0) := by
  have he : (∫ x, (∫ y, tent K y ∂ν x) ∂μ) = ∫ _ : X, (1 : ℝ) ∂μ := by
    apply integral_congr_ae
    filter_upwards [hs] with x hx
    have hm : tent K =ᵐ[ν x] (fun _ => (1 : ℝ)) :=
      hx.mono fun _ hy => tent_one hy
    simpa using integral_congr_ae hm
  have ht := h (tent K) (tent_continuous K) (tent_compact hc hne)
  rw [he] at ht
  have hp := (tendsto_const_nhds (x := ∫ _ : X, (1 : ℝ) ∂μ)).sub ht
  rw [sub_self] at hp
  refine hp.congr' (Eventually.of_forall fun j => ?_)
  have hi : Integrable (fun x => tent K (F j x)) μ :=
    (integrable_const (1 : ℝ)).mono'
      ((tent_continuous K).measurable.comp_aemeasurable (hf j)).aestronglyMeasurable
      (Eventually.of_forall fun _ => tent_norm_le _ _)
  change (∫ _ : X, (1 : ℝ) ∂μ) - (∫ x, tent K (F j x) ∂μ) = _
  rw [← integral_sub (integrable_const _) hi]
  simp [tent]

end Elastic.Young
