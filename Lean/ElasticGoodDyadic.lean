import ElasticGoodMean

/-! Dyadic telescoping and comparison of clipped means in Lemma 4. -/

open MeasureTheory Metric Module Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Elastic.Good

/-- A finite induction with the unused geometric tail still present.
No series identity or summability is assumed. -/
theorem dyadic_telescope {W : Type*} [PseudoMetricSpace W] {A : ℝ → W} {v : W}
    (hv : Tendsto A (𝓝[>] 0) (𝓝 v)) {C r : ℝ} (hc : 0 ≤ C) (hr : 0 < r)
    (hstep : ∀ t : ℝ, 0 < t → t ≤ r → dist (A (t / 2)) (A t) ≤ C * t) :
    dist v (A r) ≤ 2 * C * r := by
  let ρ (j : ℕ) := r * (1/2 : ℝ) ^ j
  have hp (j : ℕ) : 0 < ρ j := by unfold ρ; positivity
  have hb (j : ℕ) : ρ j ≤ r := by
    exact mul_le_of_le_one_right hr.le (pow_le_one₀ (by norm_num) (by norm_num))
  have hnext (j : ℕ) : ρ (j+1) = ρ j / 2 := by unfold ρ; rw [pow_succ]; ring
  have hfin (j : ℕ) : dist (A (ρ j)) (A r) + 2 * C * ρ j ≤ 2 * C * r := by
    induction j with
    | zero => simp [ρ]
    | succ j ih =>
      rw [hnext]
      linarith [dist_triangle (A (ρ j / 2)) (A (ρ j)) (A r), hstep (ρ j) (hp j) (hb j)]
  have hlim : Tendsto ρ atTop (𝓝[>] 0) := by
    apply tendsto_nhdsWithin_iff.mpr
    refine ⟨?_, Eventually.of_forall hp⟩
    simpa only [mul_zero] using
      (tendsto_pow_atTop_nhds_zero_of_lt_one (r := (1/2 : ℝ))
        (by norm_num) (by norm_num)).const_mul r
  apply le_of_tendsto ((hv.comp hlim).dist (tendsto_const_nhds (x := A r)))
  filter_upwards with j
  exact (le_add_of_nonneg_right (mul_nonneg (mul_nonneg zero_le_two hc) (hp j).le)).trans
    (hfin j)

variable {E V : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]
  [NormedAddCommGroup V] [NormedSpace ℝ V]

def mean (μ : Measure E) (f : E → V) (x : E) (r : ℝ) : V :=
  ⨍ z in clip x r, f z ∂μ

/-- At an interior Lebesgue point the clipped averages converge to f x.
The almost-everywhere assertion is proved separately by differentiation. -/
def meanLimit (μ : Measure E) (f : E → V) (x : E) : Prop :=
  Tendsto (mean μ f x) (𝓝[>] 0) (𝓝 (f x))

def retained (μ : Measure E) (f : E → V) (d : E → ℝ) : Set E :=
  {x | x ∈ ball (0 : E) 1 ∧ centered μ d x ∧ meanLimit μ f x}

/-- Unnormalized Poincaré inequality on the convex intersections. -/
def Poincare (μ : Measure E) (f : E → V) (g : E → ℝ) (P : ℝ) : Prop :=
  ∀ x ∈ ball (0 : E) 1, ∀ r : ℝ, 0 < r → r ≤ 2 →
    (∫ z in clip x r, ‖f z - mean μ f x r‖ ∂μ) ≤ P * r * (∫ z in clip x r, g z ∂μ)

def oscillation (μ : Measure E) (f : E → V) (C : ℝ) (x : E) : Prop :=
  ∀ r : ℝ, 0 < r → r ≤ 2 →
    (∫ z in clip x r, ‖f z - mean μ f x r‖ ∂μ) ≤ C * r * μ.real (clip x r)

theorem Poincare.oscillation_at {f : E → V} {g d : E → ℝ} {M P : ℝ}
    (hP : Poincare μ f g P) (hp : 0 ≤ P)
    (ig : IntegrableOn g (ball (0 : E) 1) μ) (id : IntegrableOn d (ball (0 : E) 1) μ)
    (hgd : ∀ᵐ z ∂μ.restrict (ball (0 : E) 1), g z ≤ d z + M)
    {x : E} (hx : x ∈ retained μ f d) :
    oscillation μ f (P * (2 ^ finrank ℝ E + M)) x := by
  intro r hr hr'
  have hi := gradient_integral_bound ig id hgd hx.1 hx.2.1 hr hr'
  refine (hP x hx.1 r hr hr').trans ?_
  refine (mul_le_mul_of_nonneg_left hi (mul_nonneg hp hr.le)).trans_eq ?_
  ring

variable [CompleteSpace V] {f : E → V}

/-- Compare two actual means. The oscillation is only required on the
larger intersection, and we do not require that their centers coincide. -/
theorem mean_distance (hf : IntegrableOn f (ball (0 : E) 1) μ)
    {x y : E} (hy : y ∈ ball (0 : E) 1) {C : ℝ} (hc : 0 ≤ C)
    (ho : oscillation μ f C x) {r R : ℝ} (hr : 0 < r) (hr' : r ≤ 2)
    (hR : 0 < R) (hR' : R ≤ 2) (hscale : R ≤ 2*r) (hsub : clip y r ⊆ clip x R) :
    dist (mean μ f y r) (mean μ f x R) ≤ 4 ^ finrank ℝ E * C * R := by
  apply le_of_mul_le_mul_left _ (clip_pos μ hy hr)
  have hi : IntegrableOn f (clip x R) μ := hf.mono_set inter_subset_right
  have hmean := mean_comparison hsub (clip_finite μ x R) hi (mean μ f x R)
  have hvol := clip_volume_ratio μ hy hr.le hr' hR.le hscale x
  refine (hmean.trans (ho R hR hR')).trans ?_
  refine (mul_le_mul_of_nonneg_left hvol (mul_nonneg hc hR.le)).trans_eq ?_
  ring

theorem distance_to_mean (hf : IntegrableOn f (ball (0 : E) 1) μ)
    {x : E} (hx : x ∈ ball (0 : E) 1) (hlim : meanLimit μ f x)
    {C : ℝ} (hc : 0 ≤ C) (ho : oscillation μ f C x)
    {r : ℝ} (hr : 0 < r) (hr' : r ≤ 2) :
    dist (f x) (mean μ f x r) ≤ 2 * (4 ^ finrank ℝ E * C) * r := by
  refine dyadic_telescope hlim (by positivity) hr ?_
  intro t ht ht'
  exact mean_distance hf hx hc ho (by positivity) (by linarith) ht
    (ht'.trans hr') (by linarith) (clip_mono (by linarith))

theorem two_points (hf : IntegrableOn f (ball (0 : E) 1) μ)
    {x y : E} (hx : x ∈ ball (0 : E) 1) (hy : y ∈ ball (0 : E) 1)
    (hlx : meanLimit μ f x) (hly : meanLimit μ f y) {C : ℝ} (hc : 0 ≤ C)
    (hox : oscillation μ f C x) (hoy : oscillation μ f C y) :
    dist (f x) (f y) ≤ 8 * (4 ^ finrank ℝ E * C) * dist x y := by
  by_cases he : x = y
  · simp [he]
  have hr := dist_pos.mpr he
  obtain ⟨hr', h₁, h₂⟩ := clip_pair hx hy
  let R := min (2 * dist x y) 2
  have hR : 0 < R := lt_min (by positivity) zero_lt_two
  have hR' : R ≤ 2 := min_le_right _ _
  have hscale : R ≤ 2 * dist x y := min_le_left _ _
  have h₃ := distance_to_mean hf hx hlx hc hox hr hr'
  have h₄ := distance_to_mean hf hy hly hc hoy hr hr'
  let z := mean μ f x R
  have hxz : dist (f x) z ≤ 2 * (4 ^ finrank ℝ E * C) * dist x y +
      4 ^ finrank ℝ E * C * R :=
    (dist_triangle _ _ _).trans (add_le_add h₃
      (mean_distance hf hx hc hox hr hr' hR hR' hscale h₁))
  have hyz : dist (f y) z ≤ 2 * (4 ^ finrank ℝ E * C) * dist x y +
      4 ^ finrank ℝ E * C * R :=
    (dist_triangle _ _ _).trans (add_le_add h₄
      (mean_distance hf hy hc hox hr hr' hR hR' hscale h₂))
  have hmul := mul_le_mul_of_nonneg_left hscale
    (show 0 ≤ (4 : ℝ) ^ finrank ℝ E * C by positivity)
  linarith [dist_triangle (f x) z (f y), dist_comm z (f y)]

end Elastic.Good
