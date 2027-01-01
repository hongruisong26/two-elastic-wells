import ElasticConverseWeak
import Mathlib.MeasureTheory.Constructions.BorelSpace.ContinuousLinearMap

/-! The actual two-atom probability measure, its concentration and non-Dirac property. -/
noncomputable section
namespace Elastic.Rank
open MeasureTheory Set Filter
open scoped RealInnerProductSpace Topology
variable {Z : Type*} [MeasurableSpace Z] [MeasurableSingletonClass Z] {θ : ℝ}

def mixture (θ : ℝ) (F G : Z) : Measure Z :=
  ENNReal.ofReal θ • Measure.dirac F + ENNReal.ofReal (1-θ) • Measure.dirac G

omit [MeasurableSingletonClass Z] in
theorem mixture_is_probability (h0 : 0 < θ) (h1 : θ < 1) (F G : Z) :
    IsProbabilityMeasure (mixture θ F G) := by
  constructor
  simp only [mixture,add_apply,smul_apply,Measure.dirac_apply_of_mem
    (Set.mem_univ _),smul_eq_mul,mul_one]
  rw [← ENNReal.ofReal_add h0.le (sub_nonneg.mpr h1.le)]
  simp

theorem mixture_outside (θ : ℝ) {F G : Z} {K : Set Z} (hF : F ∈ K) (hG : G ∈ K) :
    mixture θ F G Kᶜ = 0 := by
  simp [mixture,Measure.dirac_apply,hF,hG]

theorem mixture_not_dirac (h0 : 0 < θ) (h1 : θ < 1) {F G : Z} (hne : F ≠ G) :
    ∀ M : Z, mixture θ F G ≠ Measure.dirac M := by
  intro M heq
  by_cases hm : M = F
  · subst M
    have hz := congrArg (fun μ : Measure Z => μ {G}) heq
    simp [mixture,hne,ENNReal.ofReal_eq_zero] at hz
    linarith
  · have hz := congrArg (fun μ : Measure Z => μ {F}) heq
    simp [mixture,hne.symm,hm,ENNReal.ofReal_eq_zero] at hz
    linarith

theorem integral_mixture (h0 : 0 < θ) (h1 : θ < 1) (F G : Z) (φ : Z → ℝ) :
    (∫ x, φ x ∂mixture θ F G) = θ * φ F + (1-θ) * φ G := by
  have hi (z : Z) (r : ℝ) : Integrable φ (ENNReal.ofReal r • Measure.dirac z) :=
    (integrable_dirac (by simp)).smul_measure ENNReal.ofReal_ne_top
  rw [mixture,integral_add_measure (hi _ _) (hi _ _),integral_smul_measure,integral_smul_measure,
    integral_dirac,integral_dirac,ENNReal.toReal_ofReal h0.le,
    ENNReal.toReal_ofReal (sub_nonneg.mpr h1.le),smul_eq_mul,smul_eq_mul]

end Elastic.Rank
