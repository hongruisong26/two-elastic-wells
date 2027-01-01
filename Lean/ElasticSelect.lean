import ElasticTests
import ElasticYoung

open MeasureTheory Metric Set Filter Topology
namespace Elastic.Bridge
noncomputable section

variable {X Y : Type*} [MeasurableSpace X]
    [NormedAddCommGroup Y] [MeasurableSpace Y] [BorelSpace Y]

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem distance_integrable {μ : Measure X} [IsFiniteMeasure μ] {F : X → Y}
    (hf : Integrable F μ) {K : Set Y} (hk : K.Nonempty) :
    Integrable (fun x => infDist (F x) K) μ := by
  obtain ⟨y,hy⟩ := hk
  apply ((hf.sub (integrable_const y)).norm).mono'
    ((continuous_infDist_pt K).comp_aestronglyMeasurable hf.aestronglyMeasurable)
  filter_upwards with x
  rw [Real.norm_of_nonneg infDist_nonneg]
  simpa only [dist_eq_norm,Pi.sub_apply] using (infDist_le_dist_of_mem (x := F x) hy)

omit [MeasurableSpace Y] [BorelSpace Y] in
theorem assign {μ : Measure X} {U : Set X} (hu : MeasurableSet U)
    [IsFiniteMeasure (μ.restrict U)] {F : X → Y}
    (hf : Integrable F (μ.restrict U)) {W A : Set Y} (hw : W.Nonempty) (ha : A.Nonempty)
    (cw : IsCompact W) (ca : IsCompact A) {L : ℝ} (hl : hausdorffDist W A ≤ L)
    {S : Set X} (hs : MeasurableSet S) (su : S ⊆ U)
    (assign : ∀ᵐ x ∂μ.restrict U, x ∉ S → infDist (F x) A = infDist (F x) W) :
    0 ≤ (∫ x in U, infDist (F x) A ∂μ) ∧
      (∫ x in U, infDist (F x) A ∂μ) ≤ (∫ x in U, infDist (F x) W ∂μ) + L * μ.real S := by
  refine ⟨integral_nonneg (fun _ => infDist_nonneg),?_⟩
  have hfi := hausdorffEDist_ne_top_of_nonempty_of_bounded hw ha cw.isBounded ca.isBounded
  have i := (integrable_const (μ := μ.restrict U) L).indicator hs
  have est : (∫ x in U, infDist (F x) A ∂μ) ≤
      ∫ x in U, infDist (F x) W + S.indicator (fun _ => L) x ∂μ := by
    apply integral_mono_ae (distance_integrable hf ha) ((distance_integrable hf hw).add i)
    filter_upwards [assign] with x hx
    simp only [Pi.add_apply]
    by_cases h : x ∈ S
    · rw [indicator_of_mem h]
      exact (infDist_le_infDist_add_hausdorffDist hfi).trans (by gcongr)
    · rw [indicator_of_notMem h, add_zero,hx h]
  rwa [integral_add (distance_integrable hf hw) i,integral_indicator_const _ hs,
    measureReal_restrict_apply' hu, inter_eq_left.mpr su, smul_eq_mul, mul_comm _ L] at est

/-- The route from compact support of a generated measure to an L¹
single-well subsequence. The small-fraction hypothesis acts on subballs. -/
theorem one_well [NormedAddCommGroup X] [NormedSpace ℝ X] [BorelSpace X]
    [FiniteDimensional ℝ X] [Nontrivial X] [ProperSpace Y]
    {μ : Measure X} [Measure.IsAddHaarMeasure μ] {a : X} {R c ε : ℝ}
    (hr : 0 < R) (hc : 0 < c) (he : 0 < ε)
    {A B : Set Y} (ca : IsCompact A) (cb : IsCompact B) (ha : A.Nonempty) (hb : B.Nonempty)
    {F : ℕ → X → Y} {ν : X → Measure Y} [∀ x, IsProbabilityMeasure (ν x)]
    (gen : Elastic.Young.Generates (μ.restrict (ball a R)) F ν)
    (support : ∀ᵐ x ∂μ.restrict (ball a R), ∀ᵐ y ∂ν x, y ∈ A ∪ B)
    (ui : UniformIntegrable F 1 (μ.restrict (ball a R)))
    (χ : ℕ → X → ℝ) (hm : ∀ j, Measurable (χ j)) (hi : ∀ j, Integrable (χ j) μ)
    (label : ∀ j, ∀ᵐ x ∂μ.restrict (ball a R),
      (χ j x = 0 ∧ infDist (F j x) A = infDist (F j x) (A ∪ B)) ∨
      (χ j x = 1 ∧ infDist (F j x) B = infDist (F j x) (A ∪ B)))
    (small : ∀ j, ∀ z : X, ∀ r : ℝ, 0 < r → ball z r ⊆ ball a R →
      (⨍ x in ball z r, χ j x ∂μ) ≤ ε →
      c * (⨍ x in ball z r, χ j x ∂μ) ≤ (⨍ x in ball z r, infDist (F j x) (A ∪ B) ∂μ)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (Tendsto (fun j => ∫ x in ball a R, infDist (F (φ j) x) A ∂μ) atTop (𝓝 0) ∨
       Tendsto (fun j => ∫ x in ball a R, infDist (F (φ j) x) B ∂μ) atTop (𝓝 0)) := by
  let U := ball a R
  let ρ := μ.restrict U
  let W := A ∪ B
  have hw : W.Nonempty := ha.mono subset_union_left
  have cw : IsCompact W := ca.union cb
  have fin : IsFiniteMeasure (μ.restrict U) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  let d := fun (j : ℕ) (x : X) => infDist (F j x) W
  let S := fun (i : ℝ) (j : ℕ) => {x ∈ U | χ j x = i}
  have ms (i : ℝ) (j : ℕ) : MeasurableSet (S i j) :=
    measurableSet_ball.inter ((hm j) (measurableSet_singleton i))
  have hF (j : ℕ) : Integrable (F j) ρ := memLp_one_iff_integrable.mp (ui.memLp j)
  have idis (j : ℕ) : Integrable (d j) ρ := distance_integrable (hF j) hw
  have cut := gen.truncated_distance (fun j => (hF j).aemeasurable) cw hw support
  obtain ⟨p,hp⟩ := (show W.Nonempty from ha.mono subset_union_left)
  have grow (j : ℕ) : ∀ᵐ x ∂ρ, d j x ≤ ‖F j x‖ + ‖p‖ := by
    filter_upwards with x
    exact (infDist_le_dist_of_mem hp).trans (by rw [dist_eq_norm]; exact norm_sub_le _ _)
  obtain ⟨T,C,ht,hC,hh⟩ := Elastic.Balls.tail μ hc he
  let L := max (hausdorffDist W A) (hausdorffDist W B)
  refine select_well d idis (fun j => Eventually.of_forall fun x => infDist_nonneg)
    cut (uniform_tail F d idis (norm_nonneg p) grow ui)
    (fun j => μ.real (S 1 j)) (fun j => μ.real (S 0 j))
    (fun j => ∫ x in U, infDist (F j x) A ∂μ) (fun j => ∫ x in U, infDist (F j x) B ∂μ)
    (L := L) ht.le hC.le (fun _ => measureReal_nonneg) (fun _ => measureReal_nonneg) ?_ ?_ ?_
  · intro j
    rw [min_comm]
    exact hh a R (χ j) (d j) hr (hi j) (idis j) (small j)
  · intro j
    apply assign measurableSet_ball (hF j) hw ha cw ca (le_max_left _ _) (ms 1 j) (fun _ h => h.1)
    filter_upwards [label j,ae_restrict_mem measurableSet_ball] with x hx hu hn
    exact hx.elim (fun h => h.2) (fun h => (hn ⟨hu,h.1⟩).elim)
  · intro j
    apply assign measurableSet_ball (hF j) hw hb cw cb (le_max_right _ _) (ms 0 j) (fun _ h => h.1)
    filter_upwards [label j,ae_restrict_mem measurableSet_ball] with x hx hu hn
    exact hx.elim (fun h => (hn ⟨hu,h.1⟩).elim) (fun h => h.2)
end
end Elastic.Bridge
