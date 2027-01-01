import ElasticStrong
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add

/-!
Linear images of strong approximants and uniform truncations of scaled
residuals. All derivatives in the residual estimate use operator norms.
-/
open MeasureTheory Metric Module Filter Set
open scoped Topology ENNReal NNReal
noncomputable section
namespace Elastic.Good

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]
  {f : E → E} {G : E → E →L[ℝ] E}

namespace StrongApprox

omit [Nontrivial E] in
private theorem integrable_ball {Z : Type*} [NormedAddCommGroup Z] {k : E → Z}
    (h : Continuous k) : IntegrableOn k (ball (0:E) 1) μ :=
  (h.continuousOn.integrableOn_compact (isCompact_closedBall (0:E) 1)).mono_set
    ball_subset_closedBall

/-- Use a field norm dominating the operator norm without changing the
underlying maps or their actual Fréchet derivatives. -/
def image {Z : Type*} [NormedAddCommGroup Z] [NormedSpace ℝ Z] (a : StrongApprox μ f G)
    (J : (E →L[ℝ] E) →L[ℝ] Z) (dom : ∀ F, ‖F‖ ≤ ‖J F‖)
    (hG : IntegrableOn G (ball (0:E) 1) μ) :
    SmoothApprox μ f (fun x => J (G x)) where
  k := a.k
  H := fun j x => J (a.D j x)
  D := a.D
  ck := a.ck
  cH j := J.continuous.comp (a.cD j)
  cD := a.cD
  hd := a.hd
  hb j x _ u := by
    rw [mul_comm]
    exact ((a.D j x).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (dom _) (norm_nonneg u))
  tk := a.tk
  tH := by
    have hup := a.tD.const_mul ‖J‖
    rw [mul_zero] at hup
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hup
      (fun _ => integral_nonneg fun _ => norm_nonneg _) ?_
    intro j
    have hD : IntegrableOn (a.D j) (ball (0:E) 1) μ := integrable_ball (a.cD j)
    have hi : IntegrableOn (fun x => ‖G x - a.D j x‖) (ball (0:E) 1) μ := (hG.sub hD).norm
    dsimp only
    rw [← integral_const_mul]
    apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      (hi.const_mul _)
    filter_upwards with x
    rw [← map_sub]
    exact J.le_opNorm _

private theorem scaled_limit {X Y : Type*} [MeasurableSpace X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {ν : Measure X} {U : Set X}
    {p : X → Y} {q : ℕ → X → Y}
    (hq : Tendsto (fun i => ∫ x in U, ‖p x - q i x‖ ∂ν) atTop (𝓝 0))
    (c : ℝ) (j : ℕ) :
    Tendsto (fun i => ∫ x in U,
      ‖c • (p x - q j x) - c • (q i x - q j x)‖ ∂ν) atTop (𝓝 0) := by
  simp only [← smul_sub, sub_sub_sub_cancel_right, norm_smul, integral_const_mul]
  simpa only [mul_zero] using hq.const_mul ‖c‖

/-- A fixed shift and rescaling preserve the full approximation data. -/
def scaledSub (a : StrongApprox μ f G) (c : ℝ) (j : ℕ) :
    StrongApprox μ (fun x => c • (f x - a.k j x))
      (fun x => c • (G x - a.D j x)) where
  k i x := c • (a.k i x - a.k j x)
  D i x := c • (a.D i x - a.D j x)
  ck i := ((a.ck i).sub (a.ck j)).const_smul c
  cD i := ((a.cD i).sub (a.cD j)).const_smul c
  hd i x hx := ((a.hd i x hx).sub (a.hd j x hx)).const_smul c
  tk := scaled_limit a.tk c j
  tD := scaled_limit a.tD c j

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E] in
private theorem lipschitz_rescale {v : E → E} {L : ℝ≥0} (hv : LipschitzWith L v)
    (δ : ℝ≥0) : LipschitzWith (δ * L) (fun x => (δ : ℝ) • v x) := by
  apply LipschitzWith.of_dist_le_mul
  intro x y
  rw [dist_eq_norm, ← smul_sub, norm_smul, NNReal.norm_eq, ← dist_eq_norm,
    NNReal.coe_mul, mul_assoc]
  exact mul_le_mul_of_nonneg_left (hv.dist_le_mul x y) δ.coe_nonneg

/-- A uniform constant works for every approximation index and positive
threshold. No relationship between these two parameters is required. -/
theorem residual (a : StrongApprox μ f G)
    (hf : IntegrableOn f (ball (0:E) 1) μ)
    (hG : IntegrableOn G (ball (0:E) 1) μ) :
    ∃ L : ℝ≥0, ∀ δ : ℝ≥0, 0 < δ → ∀ j : ℕ, ∃ (v : E → E) (S : Set E),
      MeasurableSet S ∧ LipschitzWith (δ * L) v ∧
      EqOn (f - a.k j) v (ball (0:E) 1 \ S) ∧
      (μ.restrict (ball (0:E) 1)).real S ≤
        4 ^ finrank ℝ E * ((δ:ℝ)⁻¹ * ∫ z in ball (0:E) 1, ‖G z - a.D j z‖ ∂μ) := by
  obtain ⟨L,hL⟩ := truncation_of_approx μ E (K := {(0 : E →L[ℝ] E)})
    isCompact_singleton (singleton_nonempty _)
  refine ⟨L, ?_⟩
  intro δ hδ j
  have hp : 0 < (δ:ℝ) := NNReal.coe_pos.mpr hδ
  let c := (δ:ℝ)⁻¹
  let F := fun x => c • (f x - a.k j x)
  let H := fun x => c • (G x - a.D j x)
  have iF : IntegrableOn F (ball (0:E) 1) μ :=
    (hf.sub (integrable_ball (a.ck j))).smul c
  have iH : IntegrableOn H (ball (0:E) 1) μ :=
    (hG.sub (integrable_ball (a.cD j))).smul c
  have b : SmoothApprox μ F H :=
    (a.scaledSub c j).image (ContinuousLinearMap.id ℝ _) (fun _ => le_rfl) iH
  obtain ⟨w, S, hm, hw, he, hs⟩ := hL F H iF iH b
  refine ⟨fun x => (δ:ℝ) • w x, S, hm, lipschitz_rescale hw δ, ?_, ?_⟩
  · intro x hx
    change f x - a.k j x = (δ:ℝ) • w x
    rw [← he hx]
    exact (smul_inv_smul₀ hp.ne' _).symm
  · simpa only [H, infDist_singleton, dist_zero_right, norm_smul,
      Real.norm_of_nonneg (inv_nonneg.mpr hp.le), c, integral_const_mul] using hs

end StrongApprox
end Elastic.Good
