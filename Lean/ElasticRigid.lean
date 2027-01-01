import ElasticRigidBall

open MeasureTheory Metric Filter Set Module Elastic.Rank Elastic.Good Elastic.Radial
open scoped Topology ENNReal NNReal
noncomputable section
namespace Elastic.Rigid
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

local notation "B" => ball (0:E) 1
local notation "J" => ContinuousLinearMap.id ℝ (E →L[ℝ] E)

/-- From approach to the rotation well in L¹ to a subsequence converging
    in L¹ to one fixed rotation. The sole single-well hypothesis is stated
    for the operator norm, on the unit ball. -/
theorem rotation_l1 (hs : WeakSingleWell μ J)
    {a : E} {r : ℝ} (hr : 0 < r)
    {f : ℕ → E → E} {G : ℕ → E → E →L[ℝ] E}
    (hf : ∀ j, IntegrableOn (f j) (ball a r) μ)
    (hg : ∀ j, IntegrableOn (G j) (ball a r) μ)
    (ha : ∀ j, Nonempty (ApproxOn μ (ball a r) (f j) (G j)))
    (ht : Tendsto (fun j => ∫ x in ball a r, infDist (G j x) (SO E) ∂μ) atTop (𝓝 0)) :
    ∃ (s : ℕ → ℕ) (Q : E →L[ℝ] E), StrictMono s ∧ Q ∈ SO E ∧
      Tendsto (fun j => ∫ x in ball a r, ‖G (s j) x - Q‖ ∂μ) atTop (𝓝 0) := by
  let _ : IsFiniteMeasure (μ.restrict (ball a r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  obtain ⟨A,H,_,_,h⟩ := ball_bound μ hs a hr
  have hup := (ht.const_mul A).add (ht.sqrt.const_mul H)
  rw [Real.sqrt_zero, mul_zero, mul_zero, add_zero] at hup
  exact fixed_limit compact_SO hg hup (fun j => h _ _ (hf j) (hg j) (ha j))

end Elastic.Rigid
