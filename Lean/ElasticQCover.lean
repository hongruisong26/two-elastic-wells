import Mathlib.MeasureTheory.Covering.Vitali
import Mathlib.MeasureTheory.Measure.Haar.InnerProductSpace
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! A finite disjoint packing of the open unit ball with an arbitrary
pointwise upper bound on radii. No measurability of the bound is needed. -/
noncomputable section
namespace Elastic.QC
open MeasureTheory Measure Metric Module Filter Set
open scoped ENNReal NNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
local notation "B" => ball (0:E) 1

theorem pack {r : E → ℝ} {ε : ℝ} (hr : ∀ x ∈ B, 0 < r x) (he : 0 < ε) :
    ∃ s : Finset (E × ℝ),
      (∀ p ∈ s, 0 < p.2 ∧ p.2 ≤ r p.1 ∧ closedBall p.1 p.2 ⊆ B) ∧
      (s : Set (E × ℝ)).PairwiseDisjoint (fun p => ball p.1 p.2) ∧
      volume.real (B \ ⋃ p ∈ s, ball p.1 p.2) < ε := by
  classical
  let T := {p : E × ℝ | 0 < p.2 ∧ p.2 ≤ r p.1 ∧ closedBall p.1 p.2 ⊆ B}
  let C : ℝ≥0 := Real.toNNReal ((3:ℝ) ^ finrank ℝ E)
  have hdouble (p : E × ℝ) (_hp : p ∈ T) :
      volume (closedBall p.1 (3 * p.2)) ≤ C * volume (closedBall p.1 p.2) := by
    rw [Measure.addHaar_closedBall_mul_of_pos volume p.1 (by norm_num : (0:ℝ) < 3),
      Measure.addHaar_closedBall_center volume p.1]
    exact le_of_eq rfl
  have hi (p : E × ℝ) (hp : p ∈ T) : (interior (closedBall p.1 p.2)).Nonempty :=
    ⟨p.1,mem_interior_iff_mem_nhds.mpr (closedBall_mem_nhds p.1 hp.1)⟩
  have hf (x : E) (hx : x ∈ B) (a : ℝ) (ha : 0 < a) :
      ∃ p ∈ T, p.2 ≤ a ∧ p.1 = x := by
    obtain ⟨d,hd,hsub⟩ := nhds_basis_closedBall.mem_iff.mp (isOpen_ball.mem_nhds hx)
    exact ⟨(x,min d (min (r x) a)),⟨lt_min hd (lt_min (hr x hx) ha),
      (min_le_right _ _).trans (min_le_left _ _),
      (closedBall_subset_closedBall (min_le_left _ _)).trans hsub⟩,
      (min_le_right _ _).trans (min_le_right _ _),rfl⟩
  obtain ⟨u,hu,hcount,hdis,hzero⟩ := Vitali.exists_disjoint_covering_ae volume B T C
    Prod.snd Prod.fst (fun p => closedBall p.1 p.2) (fun _ _ => Subset.rfl)
    hdouble hi (fun _ _ => isClosed_closedBall) hf
  have hsphere : volume (⋃ p ∈ u, sphere p.1 p.2) = 0 :=
    (measure_biUnion_null_iff hcount).mpr fun p _ => Measure.addHaar_sphere volume _ _
  have hcover : volume (B \ ⋃ p ∈ u, ball p.1 p.2) = 0 := by
    refine measure_mono_null ?_ (measure_union_null hzero hsphere)
    intro x hx
    by_cases h : x ∈ ⋃ p ∈ u, closedBall p.1 p.2
    · obtain ⟨p,hp,hx'⟩ := mem_iUnion₂.mp h
      right
      refine mem_iUnion₂.mpr ⟨p,hp,?_⟩
      rw [← closedBall_sdiff_ball]
      exact ⟨hx',fun h1 => hx.2 (mem_iUnion₂.mpr ⟨p,hp,h1⟩)⟩
    · exact Or.inl ⟨hx.1,h⟩
  let : Countable u := hcount.to_subtype
  let F := fun k : Finset u => k.image (fun p => p.val)
  let R := fun k : Finset u => B \ ⋃ p ∈ F k, ball p.1 p.2
  have hm (k : Finset u) : MeasurableSet (R k) :=
    measurableSet_ball.diff (isOpen_biUnion fun p _ => isOpen_ball).measurableSet
  have hanti : Antitone R := by
    intro k l hkl x hx
    refine ⟨hx.1,fun hx' => hx.2 ?_⟩
    obtain ⟨p,hp,hx''⟩ := mem_iUnion₂.mp hx'
    exact mem_iUnion₂.mpr ⟨p,Finset.image_mono _ hkl hp,hx''⟩
  have hz : volume (⋂ k, R k) = 0 := by
    refine measure_mono_null ?_ hcover
    intro x hx
    refine ⟨(mem_iInter.mp hx ∅).1,?_⟩
    intro hp
    obtain ⟨p,hp,hx'⟩ := mem_iUnion₂.mp hp
    let q : u := ⟨p,hp⟩
    exact (mem_iInter.mp hx {q}).2 (mem_iUnion₂.mpr
      ⟨p,Finset.mem_image.mpr ⟨q,Finset.mem_singleton_self _,rfl⟩,hx'⟩)
  have hlim := tendsto_measure_iInter_atTop (μ := volume) (s := R)
    (fun k => (hm k).nullMeasurableSet) hanti
    ⟨∅,(measure_mono (show R ∅ ⊆ B from sdiff_subset)).trans_lt measure_ball_lt_top |>.ne⟩
  rw [hz] at hlim
  obtain ⟨k,hk⟩ := (hlim.eventually (gt_mem_nhds (ENNReal.ofReal_pos.mpr he))).exists
  have hku : (F k : Set (E × ℝ)) ⊆ u := by
    intro p hp
    obtain ⟨q,_,rfl⟩ := Finset.mem_image.mp hp
    exact q.property
  refine ⟨F k,fun _ hp => hu (hku hp),?_,?_⟩
  · intro p hp q hq hpq
    exact (hdis (hku hp) (hku hq) hpq).mono ball_subset_closedBall ball_subset_closedBall
  · change (volume (R k)).toReal < ε
    exact (ENNReal.toReal_strict_mono ENNReal.ofReal_ne_top hk).trans_eq
      (ENNReal.toReal_ofReal he.le)

end Elastic.QC
