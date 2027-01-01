import ElasticLine
import ElasticRotation

open MeasureTheory Metric Module
open scoped ENNReal NNReal RealInnerProductSpace
noncomputable section
namespace Elastic.Analysis

variable {ι Ω : Type*} [Fintype ι]
  [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω]
  {ν : Measure Ω} [IsProbabilityMeasure ν]

variable {μ : Measure (EuclideanSpace ℝ ι)} [Measure.IsAddHaarMeasure μ]
   {X : Ω → (EuclideanSpace ℝ ι)}

omit [MetricSpace Ω] [CompactSpace Ω] [BorelSpace Ω] [Measure.IsAddHaarMeasure μ] in
/-- Push uniform averaging on a compact parametrization of the unit ball to
    ambient Haar measure, scaled to give the unit ball mass one. -/
theorem uniform_mass (law : ν.map X = μ.restrict (ball (0 : (EuclideanSpace ℝ ι)) 1)) (hx : Measurable X) :
    μ.real (ball (0 : (EuclideanSpace ℝ ι)) 1) = 1 := by
  rw [← measureReal_restrict_apply_univ, ← law, measureReal_def,
    Measure.map_apply hx MeasurableSet.univ, Set.preimage_univ]
  exact probReal_univ (μ := ν)

omit [CompactSpace Ω] in
theorem uniform_lower [Nonempty ι] (law : ν.map X = μ.restrict (ball (0 : (EuclideanSpace ℝ ι)) 1))
    (hx : Isometry X) {p : Ω} (hp : ‖X p‖ ≤ 1)
    (r : ℝ) (hr : 0 ≤ r) (hr' : r ≤ 1) :
    (1 / 2 : ℝ) ^ Fintype.card ι * r ^ Fintype.card ι ≤ ν.real (ball p r) := by
  have he : ball p r = X ⁻¹' ball (X p) r := by
    ext x
    simp [mem_ball, hx.dist_eq]
  have h := intersection_volume μ hp hr (by linarith)
  rw [finrank_euclideanSpace, uniform_mass law hx.continuous.measurable, mul_one,
    show r / 2 = (1/2) * r by ring, mul_pow] at h
  rw [he, measureReal_def, ← Measure.map_apply hx.continuous.measurable measurableSet_ball,
    law, Measure.restrict_apply measurableSet_ball]
  exact h

/-- The diameter estimate for a centred vector field. -/
theorem centred_diameter {v : (EuclideanSpace ℝ ι) → (EuclideanSpace ℝ ι)} {K : ℝ≥0} (hv : LipschitzWith K v)
    (hx : Continuous X) (hb : ∀ p, ‖X p‖ ≤ 1) (mv : (∫ p, v (X p) ∂ν) = 0) (p : Ω) :
    ‖v (X p)‖ ≤ 2 * (K : ℝ) := by
  have hi : Integrable (fun x => v (X x)) ν :=
    (hv.continuous.comp hx).integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  have he : (∫ x, v (X p) - v (X x) ∂ν) = v (X p) := by
    rw [integral_sub (integrable_const _) hi, mv]
    simp
  have h' := norm_integral_le_integral_norm (μ := ν) (fun x => v (X p) - v (X x))
  rw [he] at h'
  refine h'.trans ?_
  calc
    _ ≤ ∫ _ : Ω, 2 * (K : ℝ) ∂ν := by
      apply integral_mono_of_nonneg (Filter.Eventually.of_forall fun _ => norm_nonneg _)
        (integrable_const _)
      filter_upwards with x
      exact (hv.norm_sub_le _ _).trans ((mul_le_mul_of_nonneg_left
        ((norm_sub_le _ _).trans (show ‖X p‖ + ‖X x‖ ≤ 2 by linarith [hb p, hb x]))
          K.coe_nonneg).trans_eq (mul_comm _ _))
    _ = _ := by simp

def coords (w : Ω → (EuclideanSpace ℝ ι)) : ι → Ω → ℝ := fun i p => w p i

omit [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] in
theorem energy_coords (w : Ω → (EuclideanSpace ℝ ι)) (x : Ω) : energy (coords w) x = ‖w x‖ ^ 2 :=
  (EuclideanSpace.real_norm_sq_eq _).symm

theorem mean_coords {w : Ω → (EuclideanSpace ℝ ι)} (hw : Continuous w) (mw : (∫ x, w x ∂ν) = 0)
    (i : ι) : (∫ x, coords w i x ∂ν) = 0 := by
  have hi : Integrable w ν :=
    hw.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ x, EuclideanSpace.proj i (w x) ∂ν) = 0
  rw [ContinuousLinearMap.integral_comp_comm _ hi, mw, map_zero]

/-- Transfer the line estimate to the independent chord law. -/
theorem uniform_chord (law : ν.map X = μ.restrict (ball (0 : (EuclideanSpace ℝ ι)) 1))
    (hx : Continuous X) {v : (EuclideanSpace ℝ ι) → (EuclideanSpace ℝ ι)} {f : (EuclideanSpace ℝ ι) → ℝ} {K : ℝ≥0} {N : Set (EuclideanSpace ℝ ι)} {C : ℝ}
    (hv : LipschitzWith K v) (hm : MeasurableSet N) (hN : μ N = 0)
    (hder : ∀ u ∈ ball (0 : (EuclideanSpace ℝ ι)) 1, u ∉ N →
      ∃ D : (EuclideanSpace ℝ ι) →L[ℝ] (EuclideanSpace ℝ ι), HasFDerivAt v D u ∧ ∀ w, |⟪w, D w⟫| ≤ ‖w‖ ^ 2 * f u)
    (hf : Measurable f) (hi : Integrable f μ) (hn : ∀ x, 0 ≤ f x) (hb : ∀ x, ‖f x‖ ≤ C) :
    (∫ z, |chord (coords (v ∘ X)) (coords X) z| ∂ν.prod ν) ≤
      4 * 2 ^ Fintype.card ι * (∫ x, f x ∂μ) := by
  have h := projected_difference hv.lipschitzOnWith hm hN hder hf hi hn hb
  rw [uniform_mass law hx.measurable, one_mul, finrank_euclideanSpace, ← mul_assoc, ← law,
    Measure.map_prod_map ν ν hx.measurable hx.measurable, integral_map] at h
  · refine le_trans (le_of_eq (integral_congr_ae ?_)) h
    filter_upwards with z
    simp only [chord, coords, Function.comp_apply, Prod.map_fst, Prod.map_snd, PiLp.inner_apply,
      PiLp.sub_apply, Real.inner_apply]
    congr 1
    exact Finset.sum_congr rfl fun i _ => by ring
  · exact (hx.prodMap hx).measurable.aemeasurable
  · have hcon : Continuous (fun z : (EuclideanSpace ℝ ι) × (EuclideanSpace ℝ ι) => |⟪z.2 - z.1, v z.2 - v z.1⟫|) :=
      ((continuous_snd.sub continuous_fst).inner
        ((hv.continuous.comp continuous_snd).sub (hv.continuous.comp continuous_fst))).abs
    exact hcon.aestronglyMeasurable

/-- Explicit constant in the displacement estimate. -/
def displacementConstant (n : ℕ) (K a : ℝ) : ℝ :=
  let A := 2 * (4 * 2 ^ n) / a
  let c := (1 / 2 : ℝ) ^ n / (4 * (2 * K) ^ n)
  A * (A / c) ^ (1 / ((n : ℝ) + 1))

/-- Integrated conclusion of the chord argument on a uniformly distributed ball.
    Here X is the isometric inclusion of the compact sample space, v is a
    Lipschitz extension of the centred displacement, and f controls its symmetric
    derivative quadratically in each direction. In the application a=1/(n+2). -/
theorem uniform_displacement [DecidableEq ι] [Nonempty ι] [Nonempty Ω]
    (law : ν.map X = μ.restrict (ball (0 : EuclideanSpace ℝ ι) 1))
    (hx : Isometry X) (bx : ∀ x, ‖X x‖ ≤ 1)
    {v : EuclideanSpace ℝ ι → EuclideanSpace ℝ ι} {f : EuclideanSpace ℝ ι → ℝ}
    {K : ℝ≥0} {N : Set (EuclideanSpace ℝ ι)} {C a : ℝ}
    (hk : 0 < (K : ℝ)) (hv : LipschitzWith K v)
    (mx : (∫ x, X x ∂ν) = 0) (mv : (∫ x, v (X x) ∂ν) = 0)
    (ha : 0 < a) (iso : ∀ i j, (∫ x, X x i * X x j ∂ν) = if i = j then a else 0)
    (hmin : ∀ i j, i ≠ j → ∀ t : ℝ,
      (∫ p, pairCost (v (X p) i) (v (X p) j) (X p i) (X p j) 0 ∂ν) ≤
        ∫ p, pairCost (v (X p) i) (v (X p) j) (X p i) (X p j) t ∂ν)
    (hm : MeasurableSet N) (hN : μ N = 0)
    (hder : ∀ u ∈ ball (0 : EuclideanSpace ℝ ι) 1, u ∉ N →
      ∃ D : EuclideanSpace ℝ ι →L[ℝ] EuclideanSpace ℝ ι,
        HasFDerivAt v D u ∧ ∀ w, |⟪w, D w⟫| ≤ ‖w‖ ^ 2 * f u)
    (hf : Measurable f) (hi : Integrable f μ) (hn : ∀ x, 0 ≤ f x) (hb : ∀ x, ‖f x‖ ≤ C) :
    (∫ x, ‖v (X x)‖ ^ 2 ∂ν) ≤ displacementConstant (Fintype.card ι) K a *
      (∫ x, f x ∂μ) ^ (1 + 1 / ((Fintype.card ι : ℝ) + 1) : ℝ) := by
  have hc : Continuous (v ∘ X) := hv.continuous.comp hx.continuous
  obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hc.norm.continuousOn
  have hc' (i : ι) : Continuous (coords (v ∘ X) i) :=
    (EuclideanSpace.proj i).continuous.comp hc
  have hx' (i : ι) : Continuous (coords X i) :=
    (EuclideanSpace.proj i).continuous.comp hx.continuous
  have bv (x) : energy (coords (v ∘ X)) x ≤ ‖v (X p)‖ ^ 2 := by
    rw [energy_coords]
    exact pow_le_pow_left₀ (norm_nonneg _) (hp (Set.mem_univ x)) 2
  have bX (x) : energy (coords X) x ≤ 1 := by
    rw [energy_coords]
    nlinarith [bx x, norm_nonneg (X x)]
  have hlip (y) : Real.sqrt (energy (coords (v ∘ X)) p) -
      Real.sqrt (energy (coords (v ∘ X)) y) ≤ (K : ℝ) * dist y p := by
    rw [energy_coords, energy_coords, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _),
      dist_comm, ← hx.dist_eq p y, dist_eq_norm]
    exact (norm_sub_norm_le _ _).trans (hv.norm_sub_le _ _)
  have h := displacement_growth hc' hx' (mean_coords hc mv) (mean_coords hx.continuous mx)
    ha iso hmin hk (norm_nonneg _) (centred_diameter hv hx.continuous bx mv p)
    (by positivity) (by positivity) (integral_nonneg hn) bv bX (energy_coords _ p) hlip
    (uniform_lower law hx (bx p)) (uniform_chord law hx.continuous hv hm hN hder hf hi hn hb)
  simp only [energy_coords, Function.comp_apply] at h
  exact h
end Elastic.Analysis
