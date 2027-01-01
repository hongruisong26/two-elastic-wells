import ElasticApproxOn
import ElasticSimilarity
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add

/-! Transport of a strong approximation from a bounded domain to the unit
ball. Only the map is divided by the radius. -/
open MeasureTheory Metric Module Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Elastic.Good
namespace ApproxOn
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ] {U : Set E}
  {f : E → E} {G : E → E →L[ℝ] E}

private theorem pull_limit {Z : Type*} [NormedAddCommGroup Z]
    {p : E → Z} {q : ℕ → E → Z}
    (hu : Bornology.IsBounded U) (hp : IntegrableOn p U μ)
    (hc : ∀ j, Continuous (q j))
    (ht : Tendsto (fun j => ∫ x in U, ‖p x - q j x‖ ∂μ) atTop (𝓝 0))
    {z : E} {r : ℝ} (sub : ball z r ⊆ U)
    {α : ℝ} (ha : 0 ≤ α) (hi : ∀ h : E → ℝ,
      (∫ x in ball (0:E) 1, h (z + r • x) ∂μ) = α * ∫ x in ball z r, h x ∂μ) :
    Tendsto (fun j => ∫ x in ball (0:E) 1,
      ‖p (z + r • x) - q j (z + r • x)‖ ∂μ) atTop (𝓝 0) := by
  have htop := ht.const_mul α
  rw [mul_zero] at htop
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
    (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
  intro j
  have iq : IntegrableOn (q j) U μ :=
    ((hc j).continuousOn.integrableOn_compact hu.isCompact_closure).mono_set subset_closure
  refine (hi (fun y => ‖p y - q j y‖)).le.trans ?_
  exact mul_le_mul_of_nonneg_left (setIntegral_mono_set (hp.sub iq).norm
    (Eventually.of_forall fun _ => norm_nonneg _) (Eventually.of_forall fun _ hx => sub hx)) ha

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
private theorem derivative_scale {k : E → E} {D : E →L[ℝ] E}
    {x z : E} {r : ℝ} (hr : 0 < r) (hd : HasFDerivAt k D (z + r • x)) :
    HasFDerivAt (fun y => r⁻¹ • k (z + r • y)) D x := by
  have ht : HasFDerivAt (fun y => z + r • y) (r • ContinuousLinearMap.id ℝ E) x :=
    ((hasFDerivAt_id (𝕜 := ℝ) x).const_smul r).const_add z
  have he : r⁻¹ • D.comp (r • ContinuousLinearMap.id ℝ E) = D := by
    ext u
    simp only [smul_apply, ContinuousLinearMap.comp_apply,
      ContinuousLinearMap.id_apply, map_smul, inv_smul_smul₀ hr.ne']
  have h := (hd.comp x ht).const_smul r⁻¹
  rw [he] at h
  exact h

/-- The two L¹ limits restrict to any subball. Boundedness ensures that
the globally continuous approximants are integrable on the original domain. -/
theorem rescale (a : ApproxOn μ U f G) (hu : Bornology.IsBounded U)
    (hf : IntegrableOn f U μ) (hg : IntegrableOn G U μ)
    (z : E) {r : ℝ} (hr : 0 < r) (sub : ball z r ⊆ U) :
    IntegrableOn (fun x => r⁻¹ • f (z + r • x)) (ball (0:E) 1) μ ∧
    IntegrableOn (fun x => G (z + r • x)) (ball (0:E) 1) μ ∧
    Nonempty (StrongApprox μ (fun x => r⁻¹ • f (z + r • x)) (fun x => G (z + r • x))) := by
  obtain ⟨α, ha, hi, _, iF, iG⟩ := Elastic.Similarity.scale μ z hr
  refine ⟨(iF f (hf.mono_set sub)).smul r⁻¹, iG G (hg.mono_set sub), ?_⟩
  have hT : Continuous (fun x : E => z + r • x) := by fun_prop
  refine ⟨{
    k := fun j x => r⁻¹ • a.k j (z + r • x)
    D := fun j x => a.D j (z + r • x)
    ck := fun j => ((a.ck j).comp hT).const_smul _
    cD := fun j => (a.cD j).comp hT
    hd := ?_
    tk := ?_
    tD := pull_limit hu hg a.cD a.tD sub ha.le hi
  }⟩
  · intro j x hx
    apply derivative_scale hr
    apply a.hd j _ (sub _)
    rw [mem_ball, dist_eq_norm, add_sub_cancel_left, norm_smul, Real.norm_of_nonneg hr.le]
    rw [mem_ball, dist_zero_right] at hx
    exact mul_lt_of_lt_one_right hr hx
  · simp only [← smul_sub, norm_smul, integral_const_mul]
    simpa only [mul_zero] using (pull_limit hu hf a.ck a.tk sub ha.le hi).const_mul ‖r⁻¹‖

end ApproxOn
end Elastic.Good
