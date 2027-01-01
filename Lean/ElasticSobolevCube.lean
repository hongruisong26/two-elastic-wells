import ElasticSobolevYoung

/-! Topological support of the law and the open unit cube. -/
noncomputable section
namespace Elastic.Sobolev
open MeasureTheory Measure Filter Set Metric Elastic.Rank
open scoped NNReal ENNReal Topology ZeroAtInfty

section Support
variable {Z : Type*} [TopologicalSpace Z] [MeasurableSpace Z]

/-- Topological support, written in the positive-neighborhood formulation. -/
def lawSupport (ρ : Measure Z) : Set Z := {M | ∀ U ∈ 𝓝 M, 0 < ρ U}

variable [T1Space Z] [MeasurableSingletonClass Z]

theorem lawSupport_mixture {θ : ℝ} (h0 : 0 < θ) (h1 : θ < 1) (F G : Z) :
    lawSupport (mixture θ F G) = {F,G} := by
  ext M
  constructor
  · intro h
    by_contra hM
    have hc : IsClosed ({F,G} : Set Z) := ((Set.finite_singleton G).insert F).isClosed
    have he := h ({F,G} : Set Z)ᶜ (hc.isOpen_compl.mem_nhds hM)
    exact he.ne (mixture_outside θ (by simp : F ∈ ({F,G} : Set Z)) (by simp : G ∈ ({F,G} : Set Z))).symm
  · intro h U hU
    simp only [Set.mem_insert_iff,Set.mem_singleton_iff] at h
    rw [mixture,add_apply,smul_apply,smul_apply,smul_eq_mul,smul_eq_mul]
    rcases h with rfl | rfl
    · rw [Measure.dirac_apply_of_mem (mem_of_mem_nhds hU), mul_one]
      exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr h0) le_self_add
    · rw [Measure.dirac_apply_of_mem (mem_of_mem_nhds hU), mul_one]
      exact lt_of_lt_of_le (ENNReal.ofReal_pos.mpr (sub_pos.mpr h1)) le_add_self

end Support

section Cube
variable (n : ℕ)
local notation "V" => EuclideanSpace ℝ (Fin n)

def openCube : Set (EuclideanSpace ℝ (Fin n)) :=
  {x | ∀ i : Fin n, x i ∈ Ioo (0:ℝ) 1}

theorem openCube_open : IsOpen (openCube n) := by
  rw [openCube,Set.ofPred_forall]
  apply isOpen_iInter_of_finite
  intro i
  exact isOpen_Ioo.preimage (by fun_prop : Continuous (fun x : V => x i))

theorem openCube_nonempty : (openCube n).Nonempty := by
  refine ⟨WithLp.toLp 2 (fun _ : Fin n => (1:ℝ)/2),?_⟩
  intro i
  change (1:ℝ)/2 ∈ Ioo 0 1
  norm_num

theorem openCube_bounded : Bornology.IsBounded (openCube n) := by
  apply (isBounded_closedBall (x := (0:V)) (r := Real.sqrt n)).subset
  intro x hx
  rw [mem_closedBall,dist_zero_right,EuclideanSpace.norm_eq]
  apply Real.sqrt_le_sqrt
  calc
    _ ≤ ∑ _i : Fin n, (1:ℝ) := by
      apply Finset.sum_le_sum
      intro i _
      rw [Real.norm_eq_abs,abs_of_pos (hx i).1]
      nlinarith [(hx i).1,(hx i).2]
    _ = _ := by simp

theorem openCube_convex : Convex ℝ (openCube n) := by
  intro x hx y hy a b ha hb hab i
  exact convex_Ioo (𝕜 := ℝ) 0 1 (hx i) (hy i) ha hb hab

theorem openCube_connected : IsConnected (openCube n) :=
  (openCube_convex n).isConnected (openCube_nonempty n)

theorem openCube_pos : 0 < volume (openCube n) :=
  (openCube_open n).measure_pos volume (openCube_nonempty n)

end Cube
end Elastic.Sobolev
