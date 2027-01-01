import ElasticProject
import ElasticSignFamily

open MeasureTheory Metric Filter Set Topology Elastic.Rank
open scoped RealInnerProductSpace NNReal ENNReal
noncomputable section
namespace Elastic.Radial
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]
  {χ d : E → ℝ} {K : Set (E →L[ℝ] E)} {M γ L : ℝ}
local notation "B" => ball (0:E) 1

/-- The three single-well bounds for a single centred map.
Assignment may use a stronger ambient norm than the operator norm. -/
structure Input (μ : Measure E) (K : Set (E →L[ℝ] E)) (χ d : E → ℝ) (M γ L : ℝ) : Prop where
  ic : IntegrableOn χ B μ
  id : IntegrableOn d B μ
  field : ∃ (y : E → E) (Q : E →L[ℝ] E) (C : ℝ≥0), LipschitzWith C y ∧
    (∀ᵐ x ∂μ.restrict B, Assigned K (fderiv ℝ y x) (χ x) (d x) L) ∧
    Energy μ y Q M ((∫ x in B, χ x ∂μ)+(∫ x in B, d x ∂μ)) γ

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem Input.positive (H : Input μ K χ d M γ L) :
    ∀ᵐ x ∂μ.restrict B, χ x ∈ Icc (0:ℝ) 1 ∧ 0 ≤ d x := by
  obtain ⟨y,Q,C,hy,ha,_⟩ := H.field
  filter_upwards [ha] with x hx
  obtain ⟨_,A,hA,hd,_⟩ := hx
  refine ⟨?_, (norm_nonneg _).trans hd⟩
  rcases hA with h | h <;> rw [h.2] <;> simp

theorem Input.controlled (H : Input μ K χ d M γ L)
    (hk : K.Nonempty) {b τ : ℝ} {n : ℕ} (ht : 0 < τ)
    (hM : 4*(1+L) ≤ M) {e f : Fin n → E} (hn : 0 < n)
    (hf : ∀ i, Elastic.Frame.Good K τ (e i,f i))
    (hb : ∀ x, b*‖x‖^2 ≤ ∑ i, mass (e i) (f i) x) :
    Controlled μ χ d n b (τ^2) M γ := by
  obtain ⟨y,Q,C,hy,ha,he⟩ := H.field
  have ht1 := Elastic.Sign.gap_le_one (hf ⟨0,hn⟩) hk
  exact ⟨H.ic,H.id,H.positive.mono (fun _ h => h.1.1),H.positive.mono (fun _ h => h.2),
    e,f,hb,fun i => ⟨_,_,he.project (hf i) ht ht1 hM hy ha⟩⟩

/-- Starting with just the contracting-plane hypothesis on the compact
set of operators and the three single-well estimates on the map, obtain
a uniform small-volume estimate. -/
theorem bounded (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (hk : SmallPhaseHypothesis K) (hL : 0 ≤ L) (hM : 4*(1+L) ≤ M) (hg : 0 < γ) :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ χ d, Input μ K χ d M γ L →
    (∫ x in B, χ x ∂μ) ≤ ε → c*(∫ x in B, χ x ∂μ) ≤ (∫ x in B, d x ∂μ) := by
  obtain ⟨τ,b,ht,hb,n,hn,e,f,hf,hbf⟩ := Elastic.Frame.finite_frames hk
  have hm : 0 ≤ M := by linarith
  obtain ⟨ε,he,h⟩ := small_fraction μ hn hb (pow_pos ht 2) hm hg
  have hp : 0 < 2 * budget n b (τ^2) M := by unfold budget; positivity
  refine ⟨ε,_,he,inv_pos.mpr hp,?_⟩
  intro χ d H hs
  rw [← div_eq_inv_mul, div_le_iff₀ hp, mul_comm]
  exact h χ d (H.controlled hk.1 ht hM hn hf hbf) hs

/-- The corresponding theorem for an original, possibly unbounded
gradient. On the difficult branch the input is one truncation with
locality, a size bound, and the three single-well estimates. -/
theorem transferred (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (hk : SmallPhaseHypothesis K) (hL : 0 ≤ L) (hM : 4*(1+L) ≤ M) (hg : 0 < γ)
    {A L' : ℝ} (ha : 0 ≤ A) (hl : 0 ≤ L') :
    ∃ ε c : ℝ, 0 < ε ∧ 0 < c ∧ ∀ χ d : E → ℝ,
      IntegrableOn χ B μ → IntegrableOn d B μ →
      (∀ᵐ x ∂μ.restrict B, χ x ∈ Icc (0:ℝ) 1 ∧ 0 ≤ d x) →
      (∫ x in B, χ x ∂μ) ≤ ε →
      ((∫ x in B, d x ∂μ) < (∫ x in B, χ x ∂μ) →
        ∃ (S : Set E) (χ' d' : E → ℝ), MeasurableSet S ∧
          (μ.restrict B).real S ≤ A * (∫ x in B, d x ∂μ) ∧
          (∀ᵐ x ∂μ.restrict B, d' x ≤ L') ∧
          (∀ᵐ x ∂μ.restrict B, x ∉ S → χ' x = χ x ∧ d' x = d x) ∧
          Input μ K χ' d' M γ L) →
      c * (∫ x in B, χ x ∂μ) ≤ (∫ x in B, d x ∂μ) := by
  obtain ⟨τ,b,ht,hb,n,hn,e,f,hf,hbf⟩ := Elastic.Frame.finite_frames hk
  have hm : 0 ≤ M := by linarith
  obtain ⟨δ,C,hδ,hC,h⟩ := after_truncation μ hn hb (pow_pos ht 2) hm hg ha hl
  refine ⟨δ,C⁻¹,hδ,by positivity,?_⟩
  intro χ d ic id h0 hsmall supp
  rw [← div_eq_inv_mul, div_le_iff₀ hC, mul_comm]
  apply h χ d ic id h0 hsmall
  intro hard
  obtain ⟨S,χ',d',hS,size,h1,same,H⟩ := supp hard
  exact ⟨S,χ',d',hS,size,(H.positive.and h1).mono (fun _ h => ⟨h.1.1,h.2⟩),
    same,H.controlled hk.1 ht hM hn hf hbf⟩

end Elastic.Radial
end
