import ElasticSobolevField
import Mathlib.MeasureTheory.Integral.Bochner.ContinuousLinearMap

/-! Scalar components of the weak derivative and invariance under almost
everywhere constant representatives of a homogeneous Young measure. -/
noncomputable section
namespace Elastic.Sobolev
open MeasureTheory Measure Filter Set Metric
open scoped NNReal ENNReal Topology ZeroAtInfty ContDiff

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem scalar_weak_gradient {D : Set E} {f : E → E} {F : E → E →L[ℝ] E}
    (h : HasWeakGradient D f F) (ℓ : E →L[ℝ] ℝ) (v : E) (φ : E → ℝ)
    (hφ : ContDiff ℝ ∞ φ) (hc : HasCompactSupport φ) (hs : tsupport φ ⊆ D) :
    IntegrableOn (fun x => φ x * ℓ (F x v)) D ∧
    IntegrableOn (fun x => fderiv ℝ φ x v * ℓ (f x)) D ∧
    (∫ x in D, φ x * ℓ (F x v)) = -(∫ x in D, fderiv ℝ φ x v * ℓ (f x)) := by
  obtain ⟨ha,hb,he⟩ := h v φ hφ hc hs
  refine ⟨?_,?_,?_⟩
  · simpa only [IntegrableOn,Function.comp_def,map_smul,smul_eq_mul] using
      ℓ.integrable_comp ha
  · simpa only [IntegrableOn,Function.comp_def,map_smul,smul_eq_mul] using
      ℓ.integrable_comp hb
  · have h' := congrArg ℓ he
    rw [map_neg,← ℓ.integral_comp_comm ha,← ℓ.integral_comp_comm hb] at h'
    simpa only [map_smul,smul_eq_mul] using h'

theorem tests_of_ae_constant {D : Set E} (hd : 0 < volume D) {G : ℕ → E → E →L[ℝ] E}
    {ν : E → Measure (E →L[ℝ] E)} {ρ : Measure (E →L[ℝ] E)}
    (h : FieldWeakStarTests D G ν) (hν : ∀ᵐ x ∂volume.restrict D, ν x = ρ) :
    WeakStarTests D G ρ := by
  have : NeZero (volume D) := ⟨hd.ne'⟩
  intro φ
  obtain ⟨hi,_,hp,hb,ht⟩ := h φ
  obtain ⟨x,hx,hx'⟩ := (hi.and hν).exists
  rw [hx'] at hx
  refine ⟨hx,hp,hb,?_⟩
  intro g hg
  obtain ⟨hj,_,hl⟩ := ht g hg
  refine ⟨hj,?_⟩
  have he : (∫ x in D, (∫ M, φ M ∂ν x) * g x) = (∫ M, φ M ∂ρ) * (∫ x in D, g x) := by
    rw [← integral_const_mul]
    apply integral_congr_ae
    filter_upwards [hν] with t hνt
    rw [hνt]
  rw [← he]
  exact hl

theorem homogeneous_iff_ae_constant {Ω : Set E} {p : ℝ≥0∞} {ρ : Measure (E →L[ℝ] E)} :
    HomogeneousGradientYoung p Ω ρ ↔
      ∃ ν : E → Measure (E →L[ℝ] E), GradientYoung p Ω ν ∧
        ∀ᵐ x ∂volume.restrict Ω, ν x = ρ := by
  constructor
  · intro h
    exact ⟨_,homogeneous_to_field h,Eventually.of_forall (fun _ => rfl)⟩
  rintro ⟨ν,⟨hp,ho,hne,hpν,_,hg⟩,hν⟩
  have : NeZero (volume Ω) := ⟨(ho.measure_pos volume hne).ne'⟩
  obtain ⟨y,hy,hy'⟩ := (hpν.and hν).exists
  rw [hy'] at hy
  refine ⟨hp,ho,hne,hy,?_⟩
  intro x r hr hs
  obtain ⟨f,G,hf,ht⟩ := hg x r hr hs
  have hb : 0 < volume (ball x r) := isOpen_ball.measure_pos volume (nonempty_ball.mpr hr)
  exact ⟨f,G,hf,tests_of_ae_constant hb ht (hν.filter_mono
    (ae_mono (Measure.restrict_mono_set volume (ball_subset_closedBall.trans hs))))⟩

end Elastic.Sobolev
