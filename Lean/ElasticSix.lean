import ElasticBounds

open MeasureTheory Metric Filter Set Topology
open scoped RealInnerProductSpace NNReal ENNReal
noncomputable section
namespace Elastic.Radial
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]
local notation "B" => ball (0:E) 1
variable {b τ M γ : ℝ} {n : ℕ}

def budget (n : ℕ) (b τ M : ℝ) : ℝ :=
  1 + (2*M/τ) + (n:ℝ)*(2*M/τ)/b

/-- Common data for a bounded displacement, expressed on a fixed
finite family of planes. No test weights or flux inequalities appear
in the input. -/
structure Controlled (μ : Measure E) (χ d : E → ℝ)
    (n : ℕ) (b τ M γ : ℝ) : Prop where
  ic : IntegrableOn χ B μ
  id : IntegrableOn d B μ
  nonneg : ∀ᵐ x ∂μ.restrict B, 0 ≤ χ x
  dpos : ∀ᵐ x ∂μ.restrict B, 0 ≤ d x
  planes : ∃ e f : Fin n → E, (∀ x, b*‖x‖^2 ≤ ∑ i, mass (e i) (f i) x) ∧
    ∀ i, ∃ u v : E → ℝ, Control μ χ d u v (e i) (f i) τ M
      ((∫ x in B, χ x ∂μ)+(∫ x in B, d x ∂μ)) γ

theorem Controlled.cost {χ d : E → ℝ}
    (H : Controlled μ χ d n b τ M γ) (hn : 0 < n) (hb : 0 < b)
    (ht : 0 < τ) (hm : 0 ≤ M) (hg : 0 < γ) {k : ℕ} (hk : 0 < k) :
    let m := ∫ x in B, χ x ∂μ
    let D := ∫ x in B, d x ∂μ
    m ≤ budget n b τ M * (D+(m+D)/k+k*(m+D)^(1+γ)) := by
  intro m D
  obtain ⟨e,f,hbf,hw⟩ := H.planes
  choose u v h using hw
  have hD : 0 ≤ D := integral_nonneg_of_ae H.dpos
  have hm' : 0 ≤ m := integral_nonneg_of_ae H.nonneg
  have hs : 0 ≤ m+D := add_nonneg hm' hD
  have wt : IntegrableOn (fun x => total k x * χ x) B μ := by
    apply Integrable.bdd_mul (c := 1) H.ic
      (show Continuous (total k : E → ℝ) by unfold total; fun_prop).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [mem_ball,dist_zero_right] at hx
    unfold total
    rw [Real.norm_eq_abs, abs_of_nonneg (by positivity)]
    exact pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg _) hx.le)
  have g := Elastic.Cost.combine (P := fun i => cone k (e i) (f i)) hb H.ic wt
    (fun i => cone_int (h i).unit1 (h i).unit2 H.ic k) H.nonneg
    (Eventually.of_forall (cone_cover hbf hk))
    ((h ⟨0,hn⟩).inner hm hs hg.le ht H.ic H.id H.dpos k)
    (fun i => (h i).outer hm hs ht H.ic H.id H.dpos hk)
  rw [Fintype.card_fin] at g
  apply g.trans
  let C := 2*M/τ
  have hc : 0 ≤ C := by unfold C; positivity
  have nn : 0 ≤ D + (m+D)/k + k*(m+D)^(1+γ) +
      C*((m+D)/k) + n*C*b⁻¹*(k*(m+D)^(1+γ)) := by positivity
  unfold budget
  unfold C at nn
  simp only [m,D,div_eq_mul_inv] at nn ⊢
  linarith only [nn]

theorem small_fraction (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (hn : 0 < n) (hb : 0 < b) (ht : 0 < τ) (hm : 0 ≤ M) (hg : 0 < γ) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ χ d : E → ℝ, Controlled μ χ d n b τ M γ →
      (∫ x in B, χ x ∂μ) ≤ ε →
      (∫ x in B, χ x ∂μ) ≤ 2*budget n b τ M*(∫ x in B, d x ∂μ) := by
  have hC : 1 ≤ budget n b τ M := by
    unfold budget
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right (by positivity)) (by positivity)
  obtain ⟨ε,he,ha⟩ := Elastic.Cost.absorb hC hg
  refine ⟨ε,he,?_⟩
  intro χ d H hs
  exact ha _ _ (integral_nonneg_of_ae H.nonneg) (integral_nonneg_of_ae H.dpos)
    hs (fun _ hk => H.cost hn hb ht hm hg hk)

/-- Quantitative truncation transfer. A new label may be different on
the discarded set. Its smallness is deduced here. -/
theorem after_truncation (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    (hn : 0 < n) (hb : 0 < b) (ht : 0 < τ) (hm : 0 ≤ M) (hg : 0 < γ)
    {A L : ℝ} (ha : 0 ≤ A) (hl : 0 ≤ L) :
    ∃ δ C : ℝ, 0 < δ ∧ 0 < C ∧ ∀ χ d : E → ℝ,
      IntegrableOn χ B μ → IntegrableOn d B μ →
      (∀ᵐ x ∂μ.restrict B, χ x ∈ Icc (0:ℝ) 1 ∧ 0 ≤ d x) →
      (∫ x in B, χ x ∂μ) ≤ δ →
      ((∫ x in B, d x ∂μ) < (∫ x in B, χ x ∂μ) →
        ∃ (S : Set E) (χ' d' : E → ℝ), MeasurableSet S ∧
        (μ.restrict B).real S ≤ A * (∫ x in B, d x ∂μ) ∧
        (∀ᵐ x ∂μ.restrict B, χ' x ∈ Icc (0:ℝ) 1 ∧ d' x ≤ L) ∧
        (∀ᵐ x ∂μ.restrict B, x ∉ S → χ' x = χ x ∧ d' x = d x) ∧
        Controlled μ χ' d' n b τ M γ) →
      (∫ x in B, χ x ∂μ) ≤ C * (∫ x in B, d x ∂μ) := by
  obtain ⟨ε,he,hs⟩ := small_fraction μ hn hb ht hm hg
  have ht' : 0 ≤ 2 * budget n b τ M := by unfold budget; positivity
  obtain ⟨δ,C,hδ,hC,H⟩ := Elastic.Cost.relabel he ha
    (show 0 ≤ 1+L*A by positivity) ht'
  refine ⟨δ,C,hδ,hC,?_⟩
  intro χ d ic id h0 hsmall supp
  apply H _ _ (integral_nonneg_of_ae (h0.mono fun _ h => h.1.1))
    (integral_nonneg_of_ae (h0.mono fun _ h => h.2)) hsmall
  intro hard
  obtain ⟨S,χ',d',hS,size,h1,same,ctrl⟩ := supp hard
  have hfin : IsFiniteMeasure (μ.restrict B) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  obtain ⟨hχ,hd⟩ := Elastic.Cost.label_change hS hl ic ctrl.ic id ctrl.id
    ((h0.and h1).mono fun _ h => ⟨h.1.1,h.2.1⟩)
    ((h0.and h1).mono fun _ h => ⟨h.1.2,h.2.2⟩) same size
  exact ⟨_,_,hχ,hd,hs χ' d' ctrl⟩

end Elastic.Radial
end
