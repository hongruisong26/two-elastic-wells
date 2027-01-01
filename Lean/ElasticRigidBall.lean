import ElasticRigidUnit

open MeasureTheory Metric Filter Set Module Elastic.Rank Elastic.Good Elastic.Radial
open scoped Topology ENNReal NNReal
noncomputable section
namespace Elastic.Rigid
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

local notation "B" => ball (0:E) 1
local notation "J" => ContinuousLinearMap.id ℝ (E →L[ℝ] E)

/-- The rescaled bound on any ball of positive radius. Its constants are
    independent of the given map and gradient. -/
theorem ball_bound (hs : WeakSingleWell μ J) (a : E) {r : ℝ} (hr : 0 < r) :
    ∃ A H : ℝ, 0 < A ∧ 0 ≤ H ∧
    ∀ (f : E → E) (G : E → E →L[ℝ] E), IntegrableOn f (ball a r) μ →
      IntegrableOn G (ball a r) μ → Nonempty (ApproxOn μ (ball a r) f G) →
      ∃ Q ∈ SO E, (∫ x in ball a r, ‖G x - Q‖ ∂μ) ≤
        A * (∫ x in ball a r, infDist (G x) (SO E) ∂μ) +
        H * √(∫ x in ball a r, infDist (G x) (SO E) ∂μ) := by
  obtain ⟨A,H,hA,hH,hu⟩ := unit_bound μ hs
  obtain ⟨α,hα,hi,_⟩ := Elastic.Similarity.scale μ a hr
  refine ⟨A,H * √α / α,hA,by positivity,?_⟩
  rintro f G hf hg ⟨ap⟩
  obtain ⟨hf',hg',ap'⟩ := ap.rescale isBounded_ball hf hg a hr (Subset.rfl)
  obtain ⟨Q,hQ,hb⟩ := hu _ _ hf' hg' ap'
  refine ⟨Q,hQ,(mul_le_mul_iff_right₀ hα).mp ?_⟩
  rw [hi (fun x => ‖G x - Q‖),hi (fun x => infDist (G x) (SO E))] at hb
  refine hb.trans_eq ?_
  rw [Real.sqrt_mul hα.le, mul_add, ← mul_assoc α (H * √α / α), mul_div_cancel₀ _ hα.ne']
  ring

/-- If each map is close in L¹ to some element of a compact target, a
    subsequence approaches one fixed element of the target in L¹. -/
theorem fixed_limit {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y]
    {ν : Measure X} [IsFiniteMeasure ν] {K : Set Y} (hk : IsCompact K)
    {G : ℕ → X → Y} (ig : ∀ j, Integrable (G j) ν)
    {d : ℕ → ℝ} (ht : Tendsto d atTop (𝓝 0))
    (h : ∀ j, ∃ Q ∈ K, (∫ x, ‖G j x - Q‖ ∂ν) ≤ d j) :
    ∃ (s : ℕ → ℕ) (Q : Y), StrictMono s ∧ Q ∈ K ∧
      Tendsto (fun j => ∫ x, ‖G (s j) x - Q‖ ∂ν) atTop (𝓝 0) := by
  choose R hR err using h
  obtain ⟨Q,hQ,s,hs,hr⟩ := hk.tendsto_subseq hR
  have hsub : Tendsto (fun j => ‖R (s j) - Q‖) atTop (𝓝 0) := by
    simpa only [Function.comp_apply,sub_self,norm_zero] using
      (hr.sub (tendsto_const_nhds (x := Q))).norm
  have hup := (ht.comp hs.tendsto_atTop).add (hsub.const_mul (ν.real univ))
  rw [mul_zero,add_zero] at hup
  refine ⟨s,Q,hs,hQ,?_⟩
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
    (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
  intro j
  let U := R (s j)
  have i₁ : Integrable (fun x => ‖G (s j) x - U‖) ν :=
    ((ig _).sub (integrable_const U)).norm
  have i₂ : Integrable (fun _ : X => ‖U - Q‖) ν := integrable_const _
  have hi : (∫ x, ‖G (s j) x - Q‖ ∂ν) ≤ ∫ x, ‖G (s j) x - U‖ + ‖U - Q‖ ∂ν :=
    integral_mono ((ig _).sub (integrable_const Q)).norm (i₁.add i₂)
      (fun x => norm_sub_le_norm_sub_add_norm_sub (G (s j) x) U Q)
  rw [integral_add i₁ i₂, integral_const, smul_eq_mul] at hi
  exact hi.trans (add_le_add (err (s j)) le_rfl)

end Elastic.Rigid
