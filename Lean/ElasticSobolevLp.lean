import ElasticSobolevWeak
import Mathlib.MeasureTheory.Function.UniformIntegrable

/-! Sobolev and uniform integrability estimates, with p ranging over the
extended nonnegative reals. In particular the endpoint p = ∞ is included. -/
noncomputable section
namespace Elastic.Sobolev
open MeasureTheory Measure Filter Set
open scoped NNReal ENNReal Topology

section Domination
variable {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y]
  {μ : Measure X} [IsFiniteMeasure μ] {F : ℕ → X → Y} {C : ℝ}

theorem uniform_norm_bound (hm : ∀ j, AEStronglyMeasurable (F j) μ)
    (hb : ∀ j, ∀ᵐ x ∂μ, ‖F j x‖ ≤ C) (p : ℝ≥0∞) :
    (⨆ j, eLpNorm (F j) p μ) < ∞ := by
  have hconst : MemLp (fun _ : X => C) p μ := memLp_const _
  apply lt_of_le_of_lt _ hconst
  apply iSup_le
  intro j
  apply eLpNorm_mono_ae (hm j)
  filter_upwards [hb j] with x hx
  exact hx.trans (Real.le_norm_self _)

theorem uniform_integrable_of_bound (hm : ∀ j, AEStronglyMeasurable (F j) μ)
    (hb : ∀ j, ∀ᵐ x ∂μ, ‖F j x‖ ≤ C) (p : ℝ≥0∞) (hp : 1 ≤ p) (hfin : p ≠ ∞) :
    UniformIntegrable F p μ := by
  refine ⟨?_,uniform_norm_bound hm hb p⟩
  have hc : UnifIntegrable (fun _ : ℕ => fun _ : X => C) p μ :=
    unifIntegrable_const hp hfin (memLp_const _)
  rw [unifIntegrable_iff] at hc ⊢
  intro ε hε
  obtain ⟨δ,hδ,h⟩ := hc ε hε
  refine ⟨δ,hδ,?_⟩
  intro j s hs
  apply le_trans _ (h j s hs)
  apply eLpNorm_mono_ae (hm j).restrict
  filter_upwards [ae_restrict_of_ae (s := s) (hb j)] with x hx
  exact hx.trans (Real.le_norm_self _)

end Domination

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

theorem memLp_on_bounded {f : E → E} (hf : Continuous f)
    {D : Set E} (hD : Bornology.IsBounded D) (p : ℝ≥0∞) :
    MemLp f p (volume.restrict D) := by
  have : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hD.measure_lt_top.ne
  obtain ⟨C,hC⟩ := hD.isCompact_closure.exists_bound_of_continuousOn hf.continuousOn
  apply MemLp.of_bound hf.aestronglyMeasurable C
  filter_upwards [ae_restrict_mem (μ := volume) (s := closure D) isClosed_closure.measurableSet
    |>.filter_mono (ae_mono (Measure.restrict_mono_set volume
      (show D ⊆ closure D from subset_closure)))] with x hx
  exact hC x hx

theorem sobolev_of_lipschitz {f : E → E} {L : ℝ≥0} (hf : LipschitzWith L f)
    (hd : ∀ᵐ x : E, DifferentiableAt ℝ f x) {D : Set E} (hD : Bornology.IsBounded D)
    (p : ℝ≥0∞) : SobolevOn p D f (fderiv ℝ f) := by
  have : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hD.measure_lt_top.ne
  refine ⟨memLp_on_bounded hf.continuous hD p,?_,lipschitz_weak_gradient hf hd D⟩
  apply MemLp.of_bound (measurable_fderiv ℝ f).aestronglyMeasurable (L:ℝ)
  exact Eventually.of_forall fun _ => norm_fderiv_le_of_lipschitz ℝ hf

def SobolevSequence (p : ℝ≥0∞) (D : Set E) (f : ℕ → E → E) (G : ℕ → E → E →L[ℝ] E) :
    Prop :=
  (∀ j, SobolevOn p D (f j) (G j)) ∧
  (⨆ j, eLpNorm (G j) p (volume.restrict D)) < ∞ ∧
  (p = 1 → UniformIntegrable G 1 (volume.restrict D))

theorem family_sobolev {f : ℕ → E → E} {L : ℝ≥0} (hf : ∀ j, LipschitzWith L (f j))
    (hd : ∀ j, ∀ᵐ x : E, DifferentiableAt ℝ (f j) x)
    {D : Set E} (hD : Bornology.IsBounded D) (p : ℝ≥0∞) :
    SobolevSequence p D f (fun j => fderiv ℝ (f j)) := by
  have : IsFiniteMeasure (volume.restrict D) := isFiniteMeasure_restrict.mpr hD.measure_lt_top.ne
  have hm (j : ℕ) : AEStronglyMeasurable (fderiv ℝ (f j)) (volume.restrict D) :=
    (measurable_fderiv ℝ (f j)).aestronglyMeasurable
  have hb (j : ℕ) : ∀ᵐ x ∂volume.restrict D, ‖fderiv ℝ (f j) x‖ ≤ (L:ℝ) :=
    Eventually.of_forall fun _ => norm_fderiv_le_of_lipschitz ℝ (hf j)
  exact ⟨fun j => sobolev_of_lipschitz (hf j) (hd j) hD p,
    uniform_norm_bound hm hb p,fun _ => uniform_integrable_of_bound hm hb 1 le_rfl (by simp)⟩

end Elastic.Sobolev
