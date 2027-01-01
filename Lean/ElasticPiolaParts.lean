import ElasticSobolevWeak
import Mathlib.Analysis.Calculus.BumpFunction.InnerProduct
import ElasticAE
import Mathlib.MeasureTheory.Function.L2Space

/-! Integration by parts for a globally Lipschitz test vanishing off the unit ball.
No trace of its gradient on the sphere is taken. -/
noncomputable section
namespace Elastic.Piola
open MeasureTheory Metric Filter Set
open scoped RealInnerProductSpace ContDiff NNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {g : E → E} {K : ℝ≥0}
local notation "B" => ball (0:E) 1

theorem derivative_outside (h0 : ∀ x, x ∉ B → g x = 0) :
    ∀ᵐ x : E, x ∉ B → fderiv ℝ g x = 0 := by
  filter_upwards [measure_eq_zero_iff_ae_notMem.mp
    (Measure.addHaar_sphere_of_ne_zero volume (0:E) one_ne_zero)] with x hx hy
  rw [mem_ball,dist_zero_right] at hy
  rw [mem_sphere,dist_zero_right] at hx
  have h : 1 < ‖x‖ := (le_of_not_gt hy).lt_of_ne (Ne.symm hx)
  have he : g =ᶠ[𝓝 x] (fun _ => (0:E)) := by
    filter_upwards [continuous_norm.continuousAt.eventually (lt_mem_nhds h)] with y hy
    apply h0 y
    rw [mem_ball,dist_zero_right]
    exact not_lt_of_ge (le_of_lt hy)
  rw [he.fderiv_eq]
  simp

theorem weak_parts (hg : LipschitzWith K g) (h0 : ∀ x, x ∉ B → g x = 0)
    {P : E → ℝ} (hp : ContDiff ℝ ∞ P) (w : E) :
    IntegrableOn (fun x => P x • fderiv ℝ g x w) B ∧
    IntegrableOn (fun x => fderiv ℝ P x w • g x) B ∧
    (∫ x in B, P x • fderiv ℝ g x w) = -(∫ x in B, fderiv ℝ P x w • g x) := by
  let χ : ContDiffBump (0:E) := ⟨1, 2, by norm_num, by norm_num⟩
  let φ (x : E) := χ x * P x
  have he (x : E) (hx : x ∈ B) : φ =ᶠ[𝓝 x] P := by
    filter_upwards [χ.eventuallyEq_one_of_mem_ball hx] with y hy
    change χ y = 1 at hy
    exact congrArg (· * P y) hy |>.trans (one_mul _)
  obtain ⟨ha,hb,hh⟩ := Sobolev.lipschitz_weak_gradient hg hg.ae_differentiableAt
    univ w φ (χ.contDiff.mul hp) χ.hasCompactSupport.mul_right (subset_univ _)
  rw [integrableOn_univ] at ha hb
  rw [setIntegral_univ, setIntegral_univ] at hh
  have hA : EqOn (fun x => φ x • fderiv ℝ g x w) (fun x => P x • fderiv ℝ g x w) B := by
    intro x hx
    dsimp only
    rw [(he x hx).eq_of_nhds]
  have hD : EqOn (fun x => fderiv ℝ φ x w • g x) (fun x => fderiv ℝ P x w • g x) B := by
    intro x hx
    dsimp only
    rw [(he x hx).fderiv_eq]
  refine ⟨ha.integrableOn.congr_fun hA measurableSet_ball,
    hb.integrableOn.congr_fun hD measurableSet_ball, ?_⟩
  rw [← setIntegral_congr_fun measurableSet_ball hA, ← setIntegral_congr_fun measurableSet_ball hD]
  have hz : ∀ᵐ x : E, x ∉ B → φ x • fderiv ℝ g x w = 0 := by
    filter_upwards [derivative_outside h0] with x hx h
    simp [hx h]
  have hz' (x : E) (hx : x ∉ B) : fderiv ℝ φ x w • g x = 0 := by simp [h0 x hx]
  rw [setIntegral_eq_integral_of_ae_compl_eq_zero hz,
    setIntegral_eq_integral_of_forall_compl_eq_zero hz', hh]

theorem scalar_parts (hg : LipschitzWith K g) (h0 : ∀ x, x ∉ B → g x = 0)
    {P : E → ℝ} (hp : ContDiff ℝ ∞ P) (w z : E) :
    IntegrableOn (fun x => P x * ⟪z, fderiv ℝ g x w⟫) B ∧
    IntegrableOn (fun x => fderiv ℝ P x w * ⟪z, g x⟫) B ∧
    (∫ x in B, P x * ⟪z, fderiv ℝ g x w⟫) = -(∫ x in B, fderiv ℝ P x w * ⟪z, g x⟫) := by
  obtain ⟨ha,hb,hh⟩ := weak_parts hg h0 hp w
  simp_rw [← real_inner_smul_right]
  refine ⟨Integrable.const_inner z ha, Integrable.const_inner z hb, ?_⟩
  rw [integral_inner (𝕜 := ℝ) ha, integral_inner (𝕜 := ℝ) hb, hh, inner_neg_right]

end Elastic.Piola
