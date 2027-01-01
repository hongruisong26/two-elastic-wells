import ElasticConverseDensity
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

/-! Multidimensional weak-star limit of actual laminate gradients, for arbitrary
integrable scalar tests, including the restriction of volume to any domain. -/
noncomputable section
namespace Elastic.Rank
open MeasureTheory Filter Set
open scoped RealInnerProductSpace Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [SecondCountableTopology E]
variable {μ ν : Measure E} [SFinite μ] [μ.IsAddLeftInvariant]
variable {θ : ℝ} {e : E}

theorem height_pulse_weak (hν : ν ≪ μ) (he : ‖e‖ = 1)
    (h0 : 0 < θ) (h1 : θ < 1) {g : E → ℝ} (hg : Integrable g ν) :
    Tendsto (fun j : ℕ => ∫ x, pulse θ (j * ⟪e,x⟫) * g x ∂ν) atTop (𝓝 0) := by
  let T := fun x : E => Int.fract ⟪e,x⟫
  have hm : Measurable T := fract_meas.comp (innerSL ℝ e).continuous.measurable
  have hac : ν.map T ≪ unitMeasure :=
    (hν.map hm).trans (folded_height_preserving_null μ he).absolutelyContinuous
  obtain ⟨f,hf,h⟩ := projected_density hm hac hg
  refine (pulse_weak_star h0 h1 hf).congr' (Eventually.of_forall ?_)
  intro j
  have hm' : Measurable (fun t : ℝ => pulse θ (j*t)) :=
    (pulse_measurable θ).comp (measurable_const.mul measurable_id)
  have heq := (h _ hm' (fun t => pulse_bound h0 h1 _)).symm
  simpa only [T,pulse_reduce] using heq

theorem laminate_derivative_ae (hν : ν ≪ μ) (he : ‖e‖ = 1)
    (h0 : 0 < θ) (h1 : θ < 1) (j : ℕ) (F G : E →L[ℝ] E) (a : E)
    (hd : ∀ x : E, F x - G x = ⟪e,x⟫ • a) :
    ∀ᵐ x ∂ν, HasFDerivAt (laminate G a e θ j)
      (if Int.fract (j*⟪e,x⟫) < θ then F else G) x := by
  apply hν.ae_le
  filter_upwards [(height_preserving_null μ he).ae
    (laminate_derivative h0 h1 j F G a e hd)] with x hx
  exact hx x rfl

theorem laminate_weak_star (hν : ν ≪ μ) (he : ‖e‖ = 1)
    (h0 : 0 < θ) (h1 : θ < 1) (F G : E →L[ℝ] E) (a : E)
    (hd : ∀ x : E, F x - G x = ⟪e,x⟫ • a) (φ : (E →L[ℝ] E) → ℝ)
    {g : E → ℝ} (hg : Integrable g ν) :
    Tendsto (fun j : ℕ => ∫ x, φ (fderiv ℝ (laminate G a e θ j) x) * g x ∂ν)
      atTop (𝓝 ((θ * φ F + (1-θ) * φ G) * ∫ x, g x ∂ν)) := by
  let c := θ * φ F + (1-θ) * φ G
  let d := φ F - φ G
  have ht := ((height_pulse_weak hν he h0 h1 hg).const_mul d).const_add (c * ∫ x, g x ∂ν)
  rw [mul_zero, add_zero] at ht
  apply ht.congr'
  apply Eventually.of_forall
  intro j
  have hu : Measurable (fun x : E => pulse θ (j * ⟪e,x⟫)) :=
    (pulse_measurable θ).comp (measurable_const.mul (innerSL ℝ e).continuous.measurable)
  have hi := bounded_mul_integrable hg hu (fun x => pulse_bound h0 h1 _)
  dsimp only
  rw [← integral_const_mul, ← integral_const_mul, ← integral_add (hg.const_mul c) (hi.const_mul d)]
  apply integral_congr_ae
  filter_upwards [laminate_derivative_ae hν he h0 h1 j F G a hd] with x hx
  rw [hx.fderiv]
  dsimp only [pulse,c,d]
  split <;> ring

set_option maxHeartbeats 800000 in
theorem laminate_on_domain {n : ℕ} (D : Set (EuclideanSpace ℝ (Fin n)))
    (e a : EuclideanSpace ℝ (Fin n)) (he : ‖e‖ = 1) (h0 : 0 < θ) (h1 : θ < 1)
    (F G : EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n))
    (hd : ∀ x, F x - G x = ⟪e,x⟫ • a)
    (φ : (EuclideanSpace ℝ (Fin n) →L[ℝ] EuclideanSpace ℝ (Fin n)) → ℝ)
    {g : EuclideanSpace ℝ (Fin n) → ℝ} (hg : IntegrableOn g D) :
    Tendsto (fun j : ℕ => ∫ x in D, φ (fderiv ℝ (laminate G a e θ j) x) * g x)
      atTop (𝓝 ((θ * φ F + (1-θ) * φ G) * ∫ x in D, g x)) :=
  laminate_weak_star (μ := (volume : Measure (EuclideanSpace ℝ (Fin n)))) (ν := volume.restrict D) Measure.restrict_le_self.absolutelyContinuous he
    h0 h1 F G a hd φ hg

end Elastic.Rank
