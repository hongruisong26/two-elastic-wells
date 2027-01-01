import ElasticKornLaw
import ElasticVariationCoord

open MeasureTheory Metric Filter Set Module Elastic.Rank Elastic.Analysis Elastic.Variation
open scoped RealInnerProductSpace Topology ENNReal NNReal
noncomputable section
namespace Elastic.Korn

def gainCoeff (n : ℕ) (K C a : ℝ) : ℝ :=
  (2 * C / a) * ((2 * C / a) / ((1/2:ℝ) ^ n / (4 * (2 * K) ^ n))) ^
    (1 / ((n : ℝ) + 1))

variable {E Ω ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [FiniteDimensional ℝ E] [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
    [BorelSpace Ω] [Fintype ι] [DecidableEq ι] {ν : Measure Ω} [IsProbabilityMeasure ν]

private theorem coord_zero {u : Ω → E} (hu : Continuous u) (h : (∫ p, u p ∂ν) = 0)
    (e : E) : (∫ p, ⟪e,u p⟫ ∂ν) = 0 := by
  have hi : Integrable u ν :=
    hu.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)
  change (∫ p, innerSL ℝ e (u p) ∂ν) = 0
  rw [ContinuousLinearMap.integral_comp_comm _ hi,h,map_zero]

theorem compact_gain [Nonempty Ω] (b : OrthonormalBasis ι ℝ E)
    {X : Ω → E} (hx : Isometry X) (bx : ∀ x, ‖X x‖ ≤ 1)
    {u : E → E} {K : ℝ≥0} {Q : E →L[ℝ] E} (hQ : Q ∈ SO E)
    (hk : 0 < (K:ℝ)) (hu : LipschitzWith K u)
    (mx : (∫ p, X p ∂ν) = 0) (mu : (∫ p, u (X p) ∂ν) = 0)
    {a C err : ℝ} (ha : 0 < a) (hc : 0 ≤ C) (he : 0 ≤ err)
    (iso : ∀ i j, (∫ p, ⟪b i,X p⟫ * ⟪b j,X p⟫ ∂ν) = if i = j then a else 0)
    (hmin : ∀ i j, i ≠ j → ∀ t : ℝ,
      (∫ p, pairCost ⟪Q (b i),u (X p)⟫ ⟪Q (b j),u (X p)⟫ ⟪b i,X p⟫ ⟪b j,X p⟫ 0 ∂ν) ≤
        ∫ p, pairCost ⟪Q (b i),u (X p)⟫ ⟪Q (b j),u (X p)⟫ ⟪b i,X p⟫ ⟪b j,X p⟫ t ∂ν)
    (vol : ∀ p : Ω, ∀ r : ℝ, 0 ≤ r → r ≤ 1 →
      (1/2 : ℝ) ^ finrank ℝ E * r ^ finrank ℝ E ≤ ν.real (ball p r))
    (ch : (∫ z : Ω × Ω, |⟪Q (X z.2 - X z.1),u (X z.2) - u (X z.1)⟫| ∂ν.prod ν) ≤ C*err) :
    (∫ p, ‖u (X p)‖ ^ 2 ∂ν) ≤ gainCoeff (finrank ℝ E) K C a *
      err ^ (1 + 1 / ((finrank ℝ E : ℝ) + 1) : ℝ) := by
  let V := fun i p => ⟪Q (b i),u (X p)⟫
  let Y := fun i p => ⟪b i,X p⟫
  have hux := hu.continuous.comp hx.continuous
  have hv (i : ι) : Continuous (V i) := continuous_const.inner hux
  have hy (i : ι) : Continuous (Y i) := continuous_const.inner hx.continuous
  have ev (x : Ω) : energy V x = ‖u (X x)‖ ^ 2 := energy_Q b hQ (u ∘ X) x
  have ey (x : Ω) : energy Y x = ‖X x‖ ^ 2 := energy_id b X x
  obtain ⟨p, _, hp⟩ := isCompact_univ.exists_isMaxOn Set.univ_nonempty hux.norm.continuousOn
  have bv (x) : energy V x ≤ ‖u (X p)‖ ^ 2 := by
    rw [ev]
    exact pow_le_pow_left₀ (norm_nonneg _) (hp (Set.mem_univ x)) 2
  have by' (x) : energy Y x ≤ 1 := by
    rw [ey]
    nlinarith [bx x, norm_nonneg (X x)]
  have hlip (y) : Real.sqrt (energy V p) - Real.sqrt (energy V y) ≤ (K : ℝ) * dist y p := by
    rw [ev, ev, Real.sqrt_sq (norm_nonneg _), Real.sqrt_sq (norm_nonneg _),
      dist_comm, ← hx.dist_eq p y, dist_eq_norm]
    exact (norm_sub_norm_le _ _).trans (hu.norm_sub_le _ _)
  have ch' : (∫ z, |chord V Y z| ∂ν.prod ν) ≤ C*err := by
    have e (z : Ω × Ω) : chord V Y z = ⟪Q (X z.2 - X z.1),u (X z.2) - u (X z.1)⟫ :=
      chord_Q b hQ (u ∘ X) X z
    simp only [e]
    exact ch
  have h := displacement_growth hv hy (fun i => coord_zero hux mu (Q (b i)))
    (fun i => coord_zero hx.continuous mx (b i)) ha iso hmin hk (norm_nonneg _)
    (Elastic.Korn.centred_diameter hu hx.continuous bx mu p)
    (by positivity) hc he bv by' (ev p) hlip (vol p) ch'
  simp only [ev] at h
  exact h

end Elastic.Korn
