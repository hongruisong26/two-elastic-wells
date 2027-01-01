import ElasticQCompare
import ElasticQGlue

open MeasureTheory Metric Set Filter
open scoped ContDiff Topology ENNReal NNReal
noncomputable section
namespace Elastic.QC
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
local notation "B" => ball (0:E) 1
local notation "m" => volume.real (ball (0:E) 1)
local notation "Op" => E →L[ℝ] E
variable {W : Set (E →L[ℝ] E)}

/-- Smooth compactly supported tests on the unit ball. -/
def Quasiconvex (g : (E →L[ℝ] E) → ℝ) : Prop :=
  ∀ (A : E →L[ℝ] E) (u:E→E), ContDiff ℝ ∞ u → tsupport u ⊆ B →
    m * g A ≤ ∫ x in B, g (A + fderiv ℝ u x)

/-- The sublevel definition using all continuous quasiconvex functions. -/
def hull (W : Set (E →L[ℝ] E)) : Set (E →L[ℝ] E) :=
  {A | ∀ g : (E →L[ℝ] E) → ℝ, Continuous g → Quasiconvex g →
      (∀ F ∈ W, g F ≤ 0) → g A ≤ 0}

variable [Nontrivial E]

/-- The perturbation can be made arbitrarily small in uniform norm. -/
theorem recovery (W : Set (E →L[ℝ] E)) {P : E → E →L[ℝ] E} (hP : Continuous P)
    {ε:ℝ} (he : 0 < ε) :
    ∃ u : E→E, ContDiff ℝ 1 u ∧ tsupport u ⊆ B ∧ (∀ y, ‖u y‖ ≤ ε) ∧
    (∫ y in B, infDist (P y + fderiv ℝ u y) W) ≤ (∫ y in B, cell W (P y)) + ε := by
  let δ := ε / (6*m)
  have hm := mass (E:=E)
  have hd : 0 < δ := by unfold δ; positivity
  let f := fun (x:E) (T:E →L[ℝ] E) => infDist (P x + T) W
  let H := fun x => cell W (P x) + 3*δ
  have hf : Continuous (Function.uncurry f) :=
    (lipschitz_infDist_pt (s:=W)).continuous.comp ((hP.comp continuous_fst).add continuous_snd)
  have hc : Continuous (fun x => cell W (P x)) := (lip W).continuous.comp hP
  obtain ⟨u,hu,hs,hb,hg⟩ := glue f hf H (hc.add continuous_const)
    (half_pos he) (fun x _ => localize W hP x hd (half_pos he))
  refine ⟨u,hu,hs,fun y => (hb y).trans (half_le_self he.le),hg.trans ?_⟩
  unfold H
  rw [integral_add (ci hc _ _) (integrableOn_const measure_ball_lt_top.ne),
    setIntegral_const,smul_eq_mul]
  have hs' : m * (3*δ) = ε / 2 := by unfold δ; field_simp; ring
  linarith only [hs']

theorem cell_test (W : Set (E →L[ℝ] E)) (A : E →L[ℝ] E)
    (u:E→E) (hu : ContDiff ℝ 1 u) (hs : tsupport u ⊆ B) :
    m * cell W A ≤ ∫ x in B, cell W (A + fderiv ℝ u x) := by
  apply le_of_forall_pos_le_add
  intro ε he
  have hp : Continuous (fun x => A + fderiv ℝ u x) :=
    continuous_const.add (hu.continuous_fderiv one_ne_zero)
  obtain ⟨v,hv,ht,_,hi⟩ := recovery W hp he
  have hs' : tsupport (u+v) ⊆ B := by
    apply Subset.trans _ (union_subset hs ht)
    apply closure_minimal _ (isClosed_closure.union isClosed_closure)
    intro x hx
    by_cases h : u x = 0
    · right
      apply subset_closure
      change v x ≠ 0
      simpa [Function.mem_support,h] using hx
    · exact Or.inl (subset_closure h)
  apply (cell_le (hu.add hv) hs' W A).trans
  apply le_trans _ hi
  unfold action
  apply le_of_eq
  apply integral_congr_ae
  filter_upwards with x
  rw [fderiv_fun_add (hu.differentiable one_ne_zero x) (hv.differentiable one_ne_zero x), add_assoc]

theorem cell_qc (W : Set (E →L[ℝ] E)) : Quasiconvex (cell W) :=
  fun A u hu hs => cell_test W A u (hu.of_le (by simp)) hs

end Elastic.QC
end
