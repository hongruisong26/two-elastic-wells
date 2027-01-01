import ElasticCost
import ElasticBalls
import ElasticBridge

open MeasureTheory Filter Metric Set Topology
namespace Elastic.Cost
noncomputable section

/-- For either test absorb its error term *under* the integral. Here
w is the weight, q is the normalized minor or tangential quadratic form,
and C dominates the distance error and the flux bound. -/
theorem weighted {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {w χ q d : X → ℝ} {C E : ℝ}
    (hc : 0 ≤ C) (hw : ∀ᵐ x ∂μ, w x ∈ Icc (0:ℝ) 1)
    (hd : ∀ᵐ x ∂μ, 0 ≤ d x)
    (sign : ∀ᵐ x ∂μ, χ x - C*d x ≤ q x)
    (hwχ : Integrable (fun x => w x * χ x) μ) (hid : Integrable d μ)
    (hwq : Integrable (fun x => w x * q x) μ)
    (flux : (∫ x, w x * q x ∂μ) ≤ C*E) :
    (∫ x, w x * χ x ∂μ) ≤ C*((∫ x, d x ∂μ)+E) := by
  have h : (∫ x, w x*χ x ∂μ) ≤ (∫ x, C*d x + w x*q x ∂μ) := by
    apply integral_mono_ae hwχ ((hid.const_mul C).add hwq)
    filter_upwards [hw,hd,sign] with x hx hy hz
    simp only [Pi.add_apply]
    linarith only [mul_le_mul_of_nonneg_left hz hx.1,
      mul_le_of_le_one_left (mul_nonneg hc hy) hx.2]
  rw [integral_add (hid.const_mul C) hwq,integral_const_mul] at h
  linarith only [h,flux]

/-- Integration data on one ball for one k. The inner normalized
minor is det J / τ² and each outer test is tᵀJt / τ. -/
structure Tests {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    (μ : Measure X) (χ d : X → ℝ) (w q : X → ℝ) (P u : ι → X → ℝ)
    (C b E G : ℝ) : Prop where
  ich : Integrable χ μ
  idist : Integrable d μ
  chpos : ∀ᵐ x ∂μ, 0 ≤ χ x
  dpos : ∀ᵐ x ∂μ, 0 ≤ d x
  w01 : ∀ᵐ x ∂μ, w x ∈ Icc (0:ℝ) 1
  inner : Integrable (fun x => w x*χ x) μ
  outer : ∀ i, Integrable (fun x => P i x*χ x) μ
  p01 : ∀ i, ∀ᵐ x ∂μ, P i x ∈ Icc (0:ℝ) 1
  frame : ∀ᵐ x ∂μ, b*w x ≤ ∑ i, P i x
  signDet : ∀ᵐ x ∂μ, χ x - C*d x ≤ q x
  signTr : ∀ i, ∀ᵐ x ∂μ, χ x - C*d x ≤ u i x
  detInt : Integrable (fun x => (1-w x)*q x) μ
  trInt : ∀ i, Integrable (fun x => P i x*u i x) μ
  detBd : (∫ x, (1-w x)*q x ∂μ) ≤ C*E
  trBd : ∀ i, (∫ x, P i x*u i x ∂μ) ≤ C*G

theorem Tests.estimate {X ι : Type*} [MeasurableSpace X] [Fintype ι]
    {μ : Measure X} {χ d w q : X → ℝ} {P u : ι → X → ℝ} {C b E G : ℝ}
    (h : Tests μ χ d w q P u C b E G) (hb : 0 < b) (hc : 0 ≤ C)
    (he : 0 ≤ E) (hg : 0 ≤ G) :
    (∫ x, χ x ∂μ) ≤ (1+C+(Fintype.card ι : ℝ)*C/b)*((∫ x, d x ∂μ)+G+E) := by
  have hi : Integrable (fun x => (1-w x)*χ x) μ := by
    simpa only [sub_mul,one_mul,Pi.sub_def] using (h.ich.sub h.inner)
  have wi : ∀ᵐ x ∂μ, 1-w x ∈ Icc (0:ℝ) 1 := by
    filter_upwards [h.w01] with x hx
    exact ⟨sub_nonneg.mpr hx.2,sub_le_self _ hx.1⟩
  have bound := combine (P := P) hb h.ich h.inner h.outer h.chpos h.frame
    (weighted (q := q) hc wi h.dpos h.signDet hi h.idist h.detInt h.detBd)
    (fun i => weighted (q := u i) hc (h.p01 i) h.dpos (h.signTr i) (h.outer i)
      h.idist (h.trInt i) (h.trBd i))
  have hn : 0 ≤ (∫ x, d x ∂μ) := integral_nonneg_of_ae h.dpos
  apply bound.trans
  rw [← mul_assoc,div_eq_mul_inv,div_eq_mul_inv]
  have error : 0 ≤ (∫ x, d x ∂μ) + G + E + C*G +
      (Fintype.card ι:ℝ)*C*b⁻¹*E := by positivity
  linarith only [error]

/-- Start with tested flux bounds on a *new* map, and include label
changes. The threshold is independent of all the maps, k and tests. -/
theorem from_tests (X ι : Type*) [MeasurableSpace X] [Fintype ι]
    {μ : Measure X} {A B C b γ : ℝ} (ha : 0 ≤ A) (hb : 0 ≤ B)
    (hc : 0 ≤ C) (hframe : 0 < b) (hg : 0 < γ) :
    ∃ δ L : ℝ, 0 < δ ∧ 0 < L ∧ ∀ m D : ℝ, 0 ≤ m → 0 ≤ D → m ≤ δ →
      (D < m → ∃ χ d : X → ℝ,
        |(∫ x, χ x ∂μ)-m| ≤ A*D ∧ (∫ x, d x ∂μ) ≤ B*D ∧
        ∀ k : ℕ, 0 < k → ∃ (w q : X → ℝ) (P u : ι → X → ℝ),
          let s := (∫ x, χ x ∂μ) + (∫ x, d x ∂μ)
          Tests μ χ d w q P u C b (k*s^(1+γ)) (s/k)) → m ≤ L*D := by
  let K := 1+C+(Fintype.card ι : ℝ)*C/b
  have hk : 1 ≤ K := by
    unfold K
    exact le_add_of_le_of_nonneg (le_add_of_nonneg_right hc) (by positivity)
  obtain ⟨ε,he,habs⟩ := absorb hk hg
  obtain ⟨δ,L,hd,hl,H⟩ := relabel he ha hb (show 0 ≤ 2*K by linarith)
  refine ⟨δ,L,hd,hl,?_⟩
  intro m D hm hD hs h
  apply H m D hm hD hs
  intro hard
  obtain ⟨χ,d,hχ,d',t⟩ := h hard
  obtain ⟨_,_,_,_,ht⟩ := t 1 Nat.one_pos
  have χp : 0 ≤ (∫ x, χ x ∂μ) := integral_nonneg_of_ae ht.chpos
  have dp : 0 ≤ (∫ x, d x ∂μ) := integral_nonneg_of_ae ht.dpos
  refine ⟨_,_,hχ,d',fun hsmall => habs _ _ χp dp hsmall ?_⟩
  intro k hkp
  obtain ⟨w,q,P,u,hk'⟩ := t k hkp
  exact hk'.estimate hframe hc (by positivity) (by positivity)

end
end Elastic.Cost
