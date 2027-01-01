import ElasticDensitySequence

/-! From the distributional gradient on an open ball to simultaneous
strong approximation of the map and its gradient. No trace is imposed. -/
noncomputable section
namespace Elastic.Density
open MeasureTheory Metric Module Filter Set
open scoped Topology ENNReal NNReal

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {a : E} {r : ℝ} {f : E → E} {G : E → E →L[ℝ] E}

/-- A contracted center leaves room for the entire translated test.
The factor in front of the gradient is exactly the derivative of contraction. -/
theorem mollify_deriv (hr : 0 < r) (hf : IntegrableOn f (ball a r))
    (hg : IntegrableOn G (ball a r)) (hw : Elastic.Sobolev.HasWeakGradient (ball a r) f G)
    (j : ℕ) (x : E) (hx : x ∈ ball a r) :
    HasFDerivAt (mollify a hr f j) (ratio j • mollify a hr G j x) x := by
  have inside : closedBall (shrink a (ratio j) x) (radius r j) ⊆ ball a r :=
    shrink_inside (ratio_pos j).le (radius_margin hr j) hx
  have hd := ((Kernel.choose E (radius_pos hr j)).weak_derivative measurableSet_ball hf hg
    hw inside).comp x (shrink_deriv a x (ratio j))
  have he (D : E →L[ℝ] E) :
      D.comp (ratio j • ContinuousLinearMap.id ℝ E) = ratio j • D := by
    ext v
    simp only [ContinuousLinearMap.comp_apply, smul_apply, ContinuousLinearMap.id_apply,
      map_smul]
  rw [he] at hd
  exact hd

/-- Strong approximation on an arbitrary positive-radius ball in a
finite-dimensional real inner product space. -/
theorem approx (hr : 0 < r) (hf : IntegrableOn f (ball a r))
    (hg : IntegrableOn G (ball a r)) (hw : Elastic.Sobolev.HasWeakGradient (ball a r) f G) :
    Nonempty (Elastic.Good.ApproxOn volume (ball a r) f G) := by
  let _ := FiniteDimensional.completeSpace ℝ E
  exact ⟨{
    k := mollify a hr f
    D := fun j x => ratio j • mollify a hr G j x
    ck := mollify_continuous hr hf
    cD := fun j => (mollify_continuous hr hg j).const_smul (ratio j)
    hd := mollify_deriv hr hf hg hw
    tk := mollify_limit hr hf
    tD := mollify_scaled_limit hr hg
  }⟩

/-- Includes both the endpoint W¹,¹ and the case p = ∞. -/
theorem of_sobolev (hr : 0 < r) {p : ℝ≥0∞} (hp : 1 ≤ p)
    (h : Elastic.Sobolev.SobolevOn p (ball a r) f G) :
    Nonempty (Elastic.Good.ApproxOn volume (ball a r) f G) := by
  have : IsFiniteMeasure (volume.restrict (ball a r)) :=
    ⟨by simpa using (measure_ball_lt_top (μ := volume) (x := a) (r := r))⟩
  exact approx hr (h.1.integrable hp) (h.2.1.integrable hp) h.2.2

end Elastic.Density
