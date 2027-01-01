import Mathlib.Analysis.Calculus.Deriv.Comp
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Slope
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace

noncomputable section
namespace Elastic.Locality
open MeasureTheory Measure Filter Set
open scoped Topology Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

/-- A fixed null sequence of translations returns to a measurable set frequently
at almost every point of that set. No finiteness of its measure is required. -/
theorem frequent_returns (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {T : Set E} (ht : MeasurableSet T) {a : ℕ → E} (ha : Tendsto a atTop (𝓝 0)) :
    ∀ᵐ x ∂μ, x ∈ T → ∃ᶠ j in atTop, x + a j ∈ T := by
  let B (m : ℕ) := T ∩ ⋂ j : ℕ, ⋂ (_ : m ≤ j), {x : E | x + a j ∈ T}ᶜ
  have hm (m : ℕ) : MeasurableSet (B m) := by
    apply ht.inter
    apply MeasurableSet.iInter
    intro j
    apply MeasurableSet.iInter
    intro _
    exact (ht.preimage (measurable_id.add_const (a j))).compl
  have hn (m : ℕ) : μ (B m) = 0 := by
    by_contra h
    have hb := Measure.sub_mem_nhds_zero_of_addHaar_pos μ (B m) (hm m) (pos_of_ne_zero h)
    obtain ⟨j,hj,hj'⟩ := ((eventually_ge_atTop m).and (ha.eventually hb)).exists
    obtain ⟨x,hx,y,hy,hxy⟩ := hj'
    have hbad : y + a j ∉ T := mem_iInter.mp (mem_iInter.mp hy.2 j) hj
    exact hbad (by rw [← hxy,add_sub_cancel]; exact hx.1)
  have hret : ∀ᵐ x ∂μ, ∀ m : ℕ, x ∉ B m := by
    rw [ae_all_iff]
    intro m
    simpa only [ae_iff,not_not,Set.ofPred_mem_eq] using hn m
  filter_upwards [hret] with x hx
  intro hxt
  rw [frequently_atTop]
  intro m
  by_contra h
  apply hx m
  refine ⟨hxt, mem_iInter.mpr fun j => mem_iInter.mpr fun hj => ?_⟩
  exact fun hmem => h ⟨j,hj,hmem⟩

def steps (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)

theorem steps_tendsto : Tendsto steps atTop (𝓝[>] 0) := by
  refine tendsto_nhdsWithin_iff.mpr ⟨tendsto_one_div_add_atTop_nhds_zero_nat,?_⟩
  exact Eventually.of_forall fun j => show 0 < steps j by unfold steps; positivity

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem quotient_limit {f : E → E} {F : E →L[ℝ] E} {x : E} (hf : HasFDerivAt f F x)
    (e : E) :
    Tendsto (fun j => (steps j)⁻¹ • (f (x + steps j • e) - f x)) atTop (𝓝 (F e)) := by
  have hline : HasDerivAt (fun t : ℝ => x + t • e) e 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const e).const_add x)
  have hd := hf.comp_hasDerivAt_of_eq 0 hline (by simp)
  simpa only [Function.comp_def,zero_smul,add_zero,zero_add] using
    hd.tendsto_slope_zero_right.comp steps_tendsto

/-- Locality for arbitrary representatives. The exceptional set can be chosen
before quantifying over the candidate derivatives, even before choosing f and g. -/
theorem coincide (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    {T : Set E} (ht : MeasurableSet T) {f g : E → E} (he : EqOn f g T) :
    ∀ᵐ x ∂μ, x ∈ T → ∀ F G : E →L[ℝ] E, HasFDerivAt f F x → HasFDerivAt g G x → F = G := by
  let b := Module.finBasis ℝ E
  have hr : ∀ᵐ x ∂μ, ∀ i, x ∈ T → ∃ᶠ j in atTop, x + steps j • b i ∈ T := by
    rw [ae_all_iff]
    intro i
    apply frequent_returns μ ht (a := fun j => steps j • b i)
    simpa only [zero_smul] using
      ((tendsto_nhdsWithin_iff.mp steps_tendsto).1.smul_const (b i))
  filter_upwards [hr] with x hx
  intro hxt F G hf hg
  apply ContinuousLinearMap.coe_injective
  apply b.ext
  intro i
  apply tendsto_nhds_unique_of_frequently_eq (quotient_limit hf (b i)) (quotient_limit hg (b i))
  exact (hx i hxt).mono fun j hj => by rw [he hj,he hxt]

end Elastic.Locality
