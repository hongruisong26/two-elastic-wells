import ElasticDirac
import ElasticApproach
import ElasticApproxOn

open MeasureTheory Metric Filter Topology Set Elastic.Sobolev Elastic.Young Elastic.Rank
open scoped ENNReal NNReal ZeroAtInfty
noncomputable section
namespace Elastic.Forward

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {ν : E → Measure (E →L[ℝ] E)} {G : ℕ → E → E →L[ℝ] E} {U : Set E}


theorem connected_dirac {Ω : Set E} {W : Set (E →L[ℝ] E)}
    (ho : IsOpen Ω) (hc : IsConnected Ω)
    (hs : ∀ᵐ x ∂volume.restrict Ω, lawSupport (ν x) ⊆ W)
    (hl : ∀ x ∈ Ω, ∃ V : Set E, IsOpen V ∧ x ∈ V ∧
        ∃ Q, ∀ᵐ y ∂volume.restrict V, ν y = Measure.dirac Q) :
    ∃ Q ∈ W, ∀ᵐ y ∂volume.restrict Ω, ν y = Measure.dirac Q := by
  have : Nonempty Ω := hc.nonempty.to_subtype
  choose V op hx Q hQ using (fun x : Ω => hl x.val x.property)
  obtain ⟨s,hs'⟩ := (HereditarilyLindelofSpace.isLindelof Ω).indexed_countable_subcover V op
    (fun x hh => mem_iUnion.mpr ⟨⟨x,hh⟩,hx _⟩)
  obtain ⟨i,hi⟩ := Elastic.Bridge.glue (μ := volume) hc (V ∘ s) (fun n => op (s n))
    hs' ν (fun n => Measure.dirac (Q (s n))) (fun n => ae_imp_of_ae_restrict (hQ (s n)))
  have he := (ae_restrict_iff' ho.measurableSet).mpr hi
  refine ⟨Q (s i),?_,he⟩
  have : NeZero (volume Ω) := ⟨(ho.measure_pos volume hc.nonempty).ne'⟩
  obtain ⟨x,hx,hv⟩ := (hs.and he).exists
  rw [hv] at hx
  apply hx
  simpa [ae_dirac_eq] using support_ae (Measure.dirac (Q (s i)))

def DensityOnBalls (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] : Prop :=
  ∀ {a : E} {r : ℝ}, 0 < r → ∀ {f : E → E} {H : E → E →L[ℝ] E},
    IntegrableOn f (ball a r) → IntegrableOn H (ball a r) →
    HasWeakGradient (ball a r) f H → Nonempty (Elastic.Good.ApproxOn volume (ball a r) f H)

def Patch (W : Set (E →L[ℝ] E)) : Prop :=
  ∀ (a : E) (r : ℝ), 0 < r → ∀ (f : ℕ → E → E) (H : ℕ → E → E →L[ℝ] E),
    (∀ j, IntegrableOn (f j) (ball a r)) → (∀ j, IntegrableOn (H j) (ball a r)) →
    (∀ j, Nonempty (Elastic.Good.ApproxOn volume (ball a r) (f j) (H j))) →
    Tendsto (fun j => ∫ x in ball a r, infDist (H j x) W) atTop (𝓝 0) →
    ∃ V : Set E, IsOpen V ∧ a ∈ V ∧ V ⊆ ball a r ∧
    ∃ (s : ℕ → ℕ) (Q : E →L[ℝ] E), StrictMono s ∧
      Tendsto (fun j => ∫ x in V, ‖H (s j) x - Q‖) atTop (𝓝 0)

theorem connected_of_patch {W : Set (E →L[ℝ] E)} (hw : IsCompact W) (hn : W.Nonempty)
    (hd : DensityOnBalls E) (h : Patch W) (p : ℝ≥0∞) : ConnectedRigidity p W := by
  intro Ω ho hc ν hy hs
  obtain ⟨hp,_,_,prob,_,gen⟩ := hy
  apply connected_dirac ho hc hs
  intro x hx
  obtain ⟨r,hr,sub⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds hx)
  obtain ⟨f,G,hf,test⟩ := gen x r hr sub
  let _ : IsFiniteMeasure (volume.restrict (ball x r)) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  have mono : volume.restrict (ball x r) ≤ volume.restrict Ω :=
    Measure.restrict_mono (ball_subset_closedBall.trans sub) le_rfl
  have fi (j) : IntegrableOn (f j) (ball x r) := (hf.1 j).1.integrable hp
  have gi (j) : IntegrableOn (G j) (ball x r) := (hf.1 j).2.1.integrable hp
  have ht := approach hp hf test (ae_mono mono prob) hw hn (ae_mono mono hs)
  obtain ⟨V,hv,hxv,hsub,s,Q,ss,lim⟩ :=
    h x r hr f G fi gi (fun j => hd hr (fi j) (gi j) (hf.1 j).2.2) ht
  exact ⟨V,hv,hxv,Q,local_dirac test (ae_mono mono prob) gi hv.measurableSet hsub s ss Q lim⟩

end Elastic.Forward
end
