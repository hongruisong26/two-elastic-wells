import ElasticQCover
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Congr
import Mathlib.MeasureTheory.Integral.Bochner.Set
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Linarith

/-! Gluing small C¹ perturbations on the balls of a finite packing.
The integrand is evaluated at the actual Fréchet derivative of the sum. -/
noncomputable section
namespace Elastic.QC
open MeasureTheory Measure Metric Module Filter Set
open scoped ENNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
local notation "B" => ball (0:E) 1

omit [Nontrivial E] [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem join_balls (s : Finset (E × ℝ))
    (hd : (s : Set (E × ℝ)).PairwiseDisjoint (fun p => ball p.1 p.2))
    {ε : ℝ} (he : 0 < ε) (g : E × ℝ → E → E)
    (hc : ∀ p ∈ s, ContDiff ℝ 1 (g p))
    (hs : ∀ p ∈ s, tsupport (g p) ⊆ ball p.1 p.2)
    (hb : ∀ p ∈ s, ∀ y, ‖g p y‖ ≤ ε) :
    ∃ u : E → E, ContDiff ℝ 1 u ∧ tsupport u ⊆ ⋃ p ∈ s, ball p.1 p.2 ∧
      (∀ y, ‖u y‖ ≤ ε) ∧ ∀ p ∈ s, ∀ y ∈ ball p.1 p.2,
        fderiv ℝ u y = fderiv ℝ (g p) y := by
  classical
  let u := fun y => ∑ p ∈ s, g p y
  have hu : ContDiff ℝ 1 u := ContDiff.sum hc
  have ht : tsupport u ⊆ ⋃ p ∈ s, tsupport (g p) := by
    apply closure_minimal _ (isClosed_biUnion_finset (fun _ _ => isClosed_tsupport _))
    intro y hy
    by_contra h
    apply hy
    refine Finset.sum_eq_zero fun p hp => image_eq_zero_of_notMem_tsupport ?_
    exact fun hyp => h (mem_iUnion₂.mpr ⟨p,hp,hyp⟩)
  have hsub : tsupport u ⊆ ⋃ p ∈ s, ball p.1 p.2 := by
    intro y hy
    obtain ⟨p,hp,hyp⟩ := mem_iUnion₂.mp (ht hy)
    exact mem_iUnion₂.mpr ⟨p,hp,hs p hp hyp⟩
  have hlocal (p : E × ℝ) (hp : p ∈ s) (y : E) (hy : y ∈ ball p.1 p.2) :
      u y = g p y := by
    apply Finset.sum_eq_single_of_mem p hp
    intro q hq hqp
    refine image_eq_zero_of_notMem_tsupport fun h => ?_
    exact Set.disjoint_left.mp (hd hq hp hqp) (hs q hq h) hy
  refine ⟨u,hu,hsub,?_,?_⟩
  · intro y
    by_cases hy : y ∈ tsupport u
    · obtain ⟨p,hp,hyp⟩ := mem_iUnion₂.mp (hsub hy)
      rw [hlocal p hp y hyp]
      exact hb p hp y
    · rw [image_eq_zero_of_notMem_tsupport hy,norm_zero]
      exact he.le
  · intro p hp y hy
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [isOpen_ball.mem_nhds hy] with z hz using hlocal p hp z hz

omit [Nontrivial E] in
theorem integrate_packing (s : Finset (E × ℝ))
    (hd : (s : Set (E × ℝ)).PairwiseDisjoint (fun p => ball p.1 p.2))
    (hs : (⋃ p ∈ s, ball p.1 p.2) ⊆ B)
    (F H : E → ℝ) (hf : Continuous F) (hh : Continuous H)
    (hi : ∀ p ∈ s, (∫ y in ball p.1 p.2, F y) ≤ ∫ y in ball p.1 p.2, H y)
    (C : ℝ) (hb : ∀ y ∈ B \ ⋃ p ∈ s, ball p.1 p.2, F y - H y ≤ C) :
    (∫ y in B, F y) ≤ (∫ y in B, H y) +
      volume.real (B \ ⋃ p ∈ s, ball p.1 p.2) * C := by
  let S := ⋃ p ∈ s, ball p.1 p.2
  have hm : MeasurableSet S := (isOpen_biUnion fun _ _ => isOpen_ball).measurableSet
  have hball (p : E × ℝ) (hp : p ∈ s) : ball p.1 p.2 ⊆ B :=
    fun _ hy => hs (mem_iUnion₂.mpr ⟨p,hp,hy⟩)
  have hF : IntegrableOn F B := (hf.continuousOn.integrableOn_compact
    (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hH : IntegrableOn H B := (hh.continuousOn.integrableOn_compact
    (isCompact_closedBall _ _)).mono_set ball_subset_closedBall
  have hS : (∫ y in S, F y) ≤ ∫ y in S, H y := by
    unfold S
    rw [integral_biUnion_finset s (fun _ _ => measurableSet_ball) hd
        (fun p hp => hF.mono_set (hball p hp)),
      integral_biUnion_finset s (fun _ _ => measurableSet_ball) hd
        (fun p hp => hH.mono_set (hball p hp))]
    exact Finset.sum_le_sum hi
  have hf' : IntegrableOn F (B \ S) := hF.mono_set sdiff_subset
  have hh' : IntegrableOn H (B \ S) := hH.mono_set sdiff_subset
  have hR : (∫ y in B \ S, F y - H y) ≤ ∫ _y in B \ S, C := by
    apply integral_mono_ae (hf'.sub hh') (integrableOn_const
      ((measure_mono (show B \ S ⊆ B from sdiff_subset)).trans_lt measure_ball_lt_top).ne)
    filter_upwards [ae_restrict_mem (measurableSet_ball.diff hm)] with y hy using hb y hy
  rw [integral_sub hf' hh',setIntegral_sdiff hm hF hs,setIntegral_sdiff hm hH hs,
    setIntegral_const,smul_eq_mul] at hR
  unfold S at *
  linarith only [hR,hS]

set_option maxHeartbeats 700000 in
theorem glue (f : E → (E →L[ℝ] E) → ℝ) (hf : Continuous (Function.uncurry f))
    (H : E → ℝ) (hH : Continuous H) {ε : ℝ} (he : 0 < ε)
    (h : ∀ x ∈ B, ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 < t → t ≤ r →
      ∃ u : E → E, ContDiff ℝ 1 u ∧ tsupport u ⊆ ball x t ∧
        (∀ y, ‖u y‖ ≤ ε) ∧
        (∫ y in ball x t, f y (fderiv ℝ u y)) ≤ ∫ y in ball x t, H y) :
    ∃ u : E → E, ContDiff ℝ 1 u ∧ tsupport u ⊆ B ∧ (∀ y, ‖u y‖ ≤ ε) ∧
      (∫ y in B, f y (fderiv ℝ u y)) ≤ (∫ y in B, H y) + ε := by
  classical
  have h0 : Continuous (fun y => f y 0 - H y) :=
    (hf.comp (continuous_id.prodMk continuous_const)).sub hH
  obtain ⟨M,hM⟩ := (isCompact_closedBall (0:E) 1).exists_bound_of_continuousOn h0.continuousOn
  let C := |M| + 1
  have hC : 0 < C := by unfold C; positivity
  choose! r hr using h
  obtain ⟨s,hs,hd,hv⟩ := pack (r := r) (fun x hx => (hr x hx).1) (div_pos he hC)
  have hsub : (⋃ p ∈ s, ball p.1 p.2) ⊆ B := by
    intro y hy
    obtain ⟨p,hp,hyp⟩ := mem_iUnion₂.mp hy
    exact (hs p hp).2.2 (ball_subset_closedBall hyp)
  have hlocal (p : E × ℝ) (hp : p ∈ s) :
      ∃ u : E → E, ContDiff ℝ 1 u ∧ tsupport u ⊆ ball p.1 p.2 ∧
        (∀ y, ‖u y‖ ≤ ε) ∧
        (∫ y in ball p.1 p.2, f y (fderiv ℝ u y)) ≤ ∫ y in ball p.1 p.2, H y := by
    obtain ⟨ht,ht',hB⟩ := hs p hp
    exact (hr p.1 (hB (mem_closedBall_self ht.le))).2 p.2 ht ht'
  choose! g hg using hlocal
  obtain ⟨u,hu,hsu,hbu,hdu⟩ := join_balls s hd he g
    (fun p hp => (hg p hp).1) (fun p hp => (hg p hp).2.1)
    (fun p hp => (hg p hp).2.2.1)
  refine ⟨u,hu,hsu.trans hsub,hbu,?_⟩
  have hc : Continuous (fun y => f y (fderiv ℝ u y)) :=
    hf.comp (continuous_id.prodMk (hu.continuous_fderiv (by norm_num)))
  refine le_trans (integrate_packing s hd hsub _ H hc hH ?_ C ?_)
    (add_le_add le_rfl ((lt_div_iff₀ hC).mp hv).le)
  · intro p hp
    refine le_trans (le_of_eq (setIntegral_congr_fun measurableSet_ball ?_)) (hg p hp).2.2.2
    intro y hy
    exact congrArg (f y) (hdu p hp y hy)
  · intro y hy
    rw [fderiv_of_notMem_tsupport ℝ (fun h => hy.2 (hsu h))]
    have hm := hM y (ball_subset_closedBall hy.1)
    rw [Real.norm_eq_abs] at hm
    exact (le_abs_self _).trans (hm.trans ((le_abs_self _).trans
      (le_add_of_nonneg_right zero_le_one)))

end Elastic.QC
