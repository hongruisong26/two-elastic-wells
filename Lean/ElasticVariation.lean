import ElasticVariationCost

/-! Minimizing the full squared displacement over SO and extracting
the plane-by-plane comparisons required by the chord argument. -/
noncomputable section
namespace Elastic.Variation
open Elastic.Rank Elastic.Analysis MeasureTheory Metric
open scoped RealInnerProductSpace

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]

private theorem integ {h : E → ℝ} (hc : Continuous h) :
    IntegrableOn h (ball (0:E) 1) μ :=
  (hc.continuousOn.integrableOn_compact (isCompact_closedBall (0:E) 1)).mono_set
    ball_subset_closedBall

/-- No prior choice of a minimizing rotation is needed. -/
theorem exists_minimum {v : E → E} (hv : Continuous v) :
    ∃ Q ∈ SO E, ∀ R ∈ SO E, (∫ x in ball (0:E) 1, ‖Q x - v x‖ ^ 2 ∂μ) ≤
      ∫ x in ball (0:E) 1, ‖R x - v x‖ ^ 2 ∂μ := by
  have hne : (SO E).Nonempty := by
    refine ⟨ContinuousLinearMap.id ℝ E, ?_, fun _ => rfl⟩
    change LinearMap.det (LinearMap.id : E →ₗ[ℝ] E) = 1
    simp
  have hc : ContinuousOn (fun Q : E →L[ℝ] E =>
      ∫ x in ball (0:E) 1, ‖Q x - v x‖ ^ 2 ∂μ) (SO E) := by
    refine continuousOn_of_dominated (bound := fun x => (‖x‖ + ‖v x‖) ^ 2)
      ?_ ?_ (integ μ (by fun_prop)) ?_
    · intro Q _
      exact ((Q.continuous.sub hv).norm.pow 2).aestronglyMeasurable
    · intro Q hQ
      filter_upwards with x
      rw [Real.norm_of_nonneg (sq_nonneg _)]
      apply pow_le_pow_left₀ (norm_nonneg _)
      simpa only [hQ.2] using norm_sub_le (Q x) (v x)
    · filter_upwards with x
      exact (show Continuous (fun Q : E →L[ℝ] E => ‖Q x - v x‖ ^ 2) by fun_prop).continuousOn
  obtain ⟨Q,hq,hmin⟩ := compact_SO.exists_isMinOn hne hc
  exact ⟨Q,hq,fun _ hr => hmin hr⟩

private theorem integ_pair {v : E → E} (hv : Continuous v) (Q : E →L[ℝ] E)
    (e d : E) (t : ℝ) :
    IntegrableOn (fun x =>
      pairCost ⟪Q e,Q x-v x⟫ ⟪Q d,Q x-v x⟫ ⟪e,x⟫ ⟪d,x⟫ t) (ball (0:E) 1) μ := by
  apply integ
  unfold pairCost
  fun_prop

/-- In coordinates, if Qᵀ(Qx − v(x)) is the displacement, zero angle
minimizes the cost in each coordinate plane. -/
theorem pair_minimum [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    {v : E → E} (hv : Continuous v) {Q : E →L[ℝ] E} (hq : Q ∈ SO E)
    (hmin : ∀ R ∈ SO E, (∫ x in ball (0:E) 1, ‖Q x - v x‖ ^ 2 ∂μ) ≤
      ∫ x in ball (0:E) 1, ‖R x - v x‖ ^ 2 ∂μ) :
    ∀ i j, i ≠ j → ∀ t : ℝ,
      (∫ x in ball (0:E) 1,
        pairCost ⟪Q (b i), Q x-v x⟫ ⟪Q (b j), Q x-v x⟫ ⟪b i,x⟫ ⟪b j,x⟫ 0 ∂μ) ≤
      ∫ x in ball (0:E) 1,
        pairCost ⟪Q (b i), Q x-v x⟫ ⟪Q (b j), Q x-v x⟫ ⟪b i,x⟫ ⟪b j,x⟫ t ∂μ := by
  intro i j hij t
  obtain ⟨R,hr,he⟩ := competitor hq (b.orthonormal.1 i) (b.orthonormal.1 j)
    (b.orthonormal.2 hij) t
  have hi (A : E →L[ℝ] E) :
      IntegrableOn (fun x => ‖A x - v x‖ ^ 2) (ball (0:E) 1) μ :=
    integ μ (by fun_prop)
  have hp := integ_pair μ hv Q (b i) (b j)
  have hc := sub_nonneg.mpr (hmin R hr)
  rw [← integral_sub (hi R) (hi Q)] at hc
  apply sub_nonneg.mp
  rw [← integral_sub (hp t) (hp 0)]
  refine hc.trans_eq (integral_congr_ae ?_)
  filter_upwards with x
  exact he x (v x)

end Elastic.Variation
