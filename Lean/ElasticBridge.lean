import Mathlib.MeasureTheory.Function.UniformIntegrable
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity

open MeasureTheory Filter Set Topology
namespace Elastic.Bridge
noncomputable section

/-- Local a.e. constants on a countable open cover give one global a.e. constant. -/
theorem glue {X Y ι : Type*} [TopologicalSpace X] [MeasurableSpace X]
    {μ : Measure X} [μ.IsOpenPosMeasure] [Countable ι]
    {Ω : Set X} (hΩ : IsConnected Ω) (U : ι → Set X) (op : ∀ i, IsOpen (U i))
    (cover : Ω ⊆ ⋃ i, U i) (ν : X → Y) (c : ι → Y)
    (loc : ∀ i, ∀ᵐ x ∂μ, x ∈ U i → ν x = c i) :
    ∃ i, ∀ᵐ x ∂μ, x ∈ Ω → ν x = c i := by
  have agree (i j : ι) (hne : (U i ∩ U j).Nonempty) : c i = c j := by
    by_contra ne
    apply ((op i).inter (op j) |>.measure_pos μ hne).ne'
    apply measure_eq_zero_iff_ae_notMem.mpr
    filter_upwards [loc i,loc j] with x hi hj hx
    exact ne ((hi hx.1).symm.trans (hj hx.2))
  obtain ⟨x,hx⟩ := hΩ.nonempty
  obtain ⟨i,hi⟩ := mem_iUnion.mp (cover hx)
  let A := ⋃ j : {j // c j = c i}, U j.val
  let B := ⋃ j : {j // c j ≠ c i}, U j.val
  have oA : IsOpen A := isOpen_iUnion (fun j => op j.val)
  have oB : IsOpen B := isOpen_iUnion (fun j => op j.val)
  have disj : Disjoint A B := by
    apply disjoint_left.2
    intro y hay hby
    obtain ⟨j,hj⟩ := mem_iUnion.mp hay
    obtain ⟨k,hk⟩ := mem_iUnion.mp hby
    exact k.property ((agree k j ⟨y,hk,hj⟩).trans j.property)
  have sub : Ω ⊆ A ∪ B := by
    intro y hy
    obtain ⟨j,hj⟩ := mem_iUnion.mp (cover hy)
    by_cases e : c j = c i
    · exact .inl (mem_iUnion.mpr ⟨⟨j,e⟩,hj⟩)
    · exact .inr (mem_iUnion.mpr ⟨⟨j,e⟩,hj⟩)
  have hxA : x ∈ A := mem_iUnion.mpr ⟨⟨i,rfl⟩,hi⟩
  have hA := hΩ.isPreconnected.subset_left_of_subset_union oA oB disj sub ⟨x,hx,hxA⟩
  refine ⟨i,?_⟩
  filter_upwards [ae_all_iff.mpr loc] with y hl hy
  obtain ⟨j,hj⟩ := mem_iUnion.mp (hA hy)
  exact (hl j.val hj).trans j.property

/-- Choose a phase on a subsequence without claiming that the original
sequence stays near the same well. -/
theorem choose_phase (p q : ℕ → ℝ)
    (h : Tendsto (fun j => min (p j) (q j)) atTop (𝓝 0)) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (Tendsto (p ∘ φ) atTop (𝓝 0) ∨ Tendsto (q ∘ φ) atTop (𝓝 0)) := by
  have step : ∃ᶠ j in atTop, p j ≤ q j ∨ q j ≤ p j :=
    (Eventually.of_forall (fun j => le_total (p j) (q j))).frequently
  rcases frequently_or_distrib.mp step with hp|hq
  · obtain ⟨φ,hφ,he⟩ := extraction_of_frequently_atTop hp
    exact ⟨φ,hφ,.inl ((h.comp hφ.tendsto_atTop).congr
      (fun j => min_eq_left (he j)))⟩
  · obtain ⟨φ,hφ,he⟩ := extraction_of_frequently_atTop hq
    exact ⟨φ,hφ,.inr ((h.comp hφ.tendsto_atTop).congr
      (fun j => min_eq_right (he j)))⟩

/-- An actual UniformIntegrable hypothesis on a sequence of gradients
gives the positive-part tail used in uncut, for every distance satisfying
the growth bound d ≤ ‖F‖ + B. No strong measurability representative
of F has to be fixed. -/
theorem uniform_tail {X E : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    [NormedAddCommGroup E] (F : ℕ → X → E) (d : ℕ → X → ℝ) {B : ℝ}
    (hi : ∀ j, Integrable (d j) μ) (hb : 0 ≤ B)
    (grow : ∀ j, ∀ᵐ x ∂μ, d j x ≤ ‖F j x‖ + B)
    (h : UniformIntegrable F 1 μ) :
    ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 1 ≤ R ∧
      ∀ j, (∫ x, max (d j x-R) 0 ∂μ) < ε := by
  intro ε he
  obtain ⟨C,hC⟩ := h.spec one_ne_zero (by simp) (ENNReal.ofReal_pos.mpr (half_pos he))
  let R : ℝ := C + B + 1
  refine ⟨R, by unfold R; linarith [C.coe_nonneg], ?_⟩
  intro j
  let f := fun x => max (d j x-R) 0
  have it : Integrable f μ := ((hi j).sub (integrable_const R)).sup (integrable_const 0)
  have hn (x : X) : 0 ≤ f x := le_max_right _ _
  refine lt_of_le_of_lt ?_ (half_lt_self he)
  apply (ENNReal.ofReal_le_ofReal_iff (half_pos he).le).mp
  have eq : (fun x => ‖f x‖) = f := funext (fun x => (Real.norm_of_nonneg (hn x)))
  have eq1 := ofReal_integral_norm_eq_lintegral_eNorm it
  rw [eq,← eLpNorm_one_eq_lintegral_eNorm it.aestronglyMeasurable] at eq1
  rw [eq1]
  refine le_trans (eLpNorm_mono_ae it.aestronglyMeasurable ?_) (hC j)
  filter_upwards [grow j] with x hx
  rw [Real.norm_of_nonneg (hn x)]
  by_cases hcx : C ≤ ‖F j x‖₊
  · rw [indicator_of_mem hcx]
    exact max_le (by unfold R; linarith [C.coe_nonneg]) (norm_nonneg _)
  · have aux : ‖F j x‖ < (C:ℝ) := by exact_mod_cast lt_of_not_ge hcx
    rw [indicator_of_notMem hcx,norm_zero]
    exact max_le (by unfold R; linarith) le_rfl

/-- Pass from the compactly supported test to the unbounded distance,
using a uniform positive-part tail bound. -/
theorem uncut {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (d : ℕ → X → ℝ) (hi : ∀ j, Integrable (d j) μ)
    (hp : ∀ j, ∀ᵐ x ∂μ, 0 ≤ d j x)
    (hcut : Tendsto (fun j => ∫ x, min 1 (d j x) ∂μ) atTop (𝓝 0))
    (htail : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 1 ≤ R ∧
      ∀ j, (∫ x, max (d j x-R) 0 ∂μ) < ε) :
    Tendsto (fun j => ∫ x, d j x ∂μ) atTop (𝓝 0) := by
  apply Metric.tendsto_nhds.mpr
  intro ε he
  obtain ⟨R,hR,h⟩ := htail (ε/2) (half_pos he)
  have hR' : 0 < R := by linarith
  filter_upwards [hcut.eventually (gt_mem_nhds (by positivity : 0 < ε/2/R))] with j hj
  have h1 := (lt_div_iff₀ hR').mp hj
  rw [Real.dist_eq, sub_zero, abs_of_nonneg (integral_nonneg_of_ae (hp j))]
  have ia : Integrable (fun x => R * min 1 (d j x)) μ := ((integrable_const (1:ℝ)).inf (hi j)).const_mul R
  have ib : Integrable (fun x => max (d j x-R) 0) μ := ((hi j).sub (integrable_const R)).sup (integrable_const 0)
  have aux : (∫ x, d j x ∂μ) ≤
      ∫ x, R*min 1 (d j x) + max (d j x-R) 0 ∂μ := by
    apply integral_mono_ae (hi j) (ia.add ib)
    filter_upwards [hp j] with x hx
    simp only [Pi.add_apply]
    rcases le_total 1 (d j x) with hl|hl
    · rw [min_eq_left hl]
      linarith [le_max_left (d j x-R) 0]
    · rw [min_eq_right hl]
      nlinarith [le_max_right (d j x-R) 0]
  rw [integral_add ia ib, integral_const_mul] at aux
  linarith only [aux,h j,h1]

/-- The tail estimate, the test limit and uniform tails suffice to identify
a subsequence for one well in L¹, including the endpoint. Here a,b are
the two phase masses and f,g are the single-well distance integrals. -/
theorem select_well {X : Type*} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]
    (d : ℕ → X → ℝ) (hi : ∀ j, Integrable (d j) μ)
    (hp : ∀ j, ∀ᵐ x ∂μ, 0 ≤ d j x)
    (hcut : Tendsto (fun j => ∫ x, min 1 (d j x) ∂μ) atTop (𝓝 0))
    (htail : ∀ ε : ℝ, 0 < ε → ∃ R : ℝ, 1 ≤ R ∧
      ∀ j, (∫ x, max (d j x-R) 0 ∂μ) < ε)
    (a b f g : ℕ → ℝ) {T C L : ℝ} (ht : 0 ≤ T) (hc : 0 ≤ C)
    (ha : ∀ j, 0 ≤ a j) (hb : ∀ j, 0 ≤ b j)
    (prop : ∀ j, min (a j) (b j) ≤ C*(∫ x, max (d j x-T) 0 ∂μ))
    (hf : ∀ j, 0 ≤ f j ∧ f j ≤ (∫ x, d j x ∂μ) + L*a j)
    (hg : ∀ j, 0 ≤ g j ∧ g j ≤ (∫ x, d j x ∂μ) + L*b j) :
    ∃ φ : ℕ → ℕ, StrictMono φ ∧
      (Tendsto (f ∘ φ) atTop (𝓝 0) ∨ Tendsto (g ∘ φ) atTop (𝓝 0)) := by
  have hd := uncut d hi hp hcut htail
  have hmin : Tendsto (fun j => min (a j) (b j)) atTop (𝓝 0) := by
    have hu := hd.const_mul C
    rw [mul_zero] at hu
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun j => le_min (ha j) (hb j)) (fun j => (prop j).trans ?_)
    apply mul_le_mul_of_nonneg_left _ hc
    have it : Integrable (fun x => max (d j x-T) 0) μ :=
      ((hi j).sub (integrable_const T)).sup (integrable_const 0)
    apply integral_mono_ae it (hi j)
    filter_upwards [hp j] with x hx
    exact max_le (by linarith) hx
  obtain ⟨φ,hφ,h⟩ := choose_phase a b hmin
  have step (v w : ℕ → ℝ) (h1 : Tendsto (v ∘ φ) atTop (𝓝 0))
      (h2 : ∀ j, 0 ≤ w j ∧ w j ≤ (∫ x, d j x ∂μ) + L*v j) :
      Tendsto (w ∘ φ) atTop (𝓝 0) := by
    have hu := (hd.comp hφ.tendsto_atTop).add (h1.const_mul L)
    rw [mul_zero,add_zero] at hu
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun j => (h2 (φ j)).1) (fun j => (h2 (φ j)).2)
  exact ⟨φ,hφ,h.imp (fun hh => step a f hh hf) (fun hh => step b g hh hg)⟩
end
end Elastic.Bridge
