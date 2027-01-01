import ElasticMasses
import ElasticDensity
import ElasticRigidMetric

open MeasureTheory Metric Filter Topology Set Elastic.Sobolev Elastic.Young Elastic.Rank
open scoped ENNReal NNReal ZeroAtInfty
noncomputable section
namespace Elastic.Forward

open Elastic.Radial Elastic.BallEstimate Elastic.Good
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
  {K : Set (E →L[ℝ] E)}
local notation "J" => Elastic.MetricLink.encode b

omit [Nontrivial E] in
theorem density : DensityOnBalls E := by
  intro a r hr f G hf hg hw
  exact Elastic.Density.approx hr hf hg hw

omit [Nontrivial E] in
theorem combine (hk : SmallPhaseHypothesis K) (tail : TailEstimate volume b K)
    (hs : Patch (SO E)) (ht : Patch K) : Patch (SO E ∪ K) := by
  obtain ⟨D,hD⟩ := distance_masses b hk tail
  intro a r hr f G hf hg ha hl
  let U := ball a r
  let p := fun j => ∫ x in U, infDist (G j x) (SO E)
  let q := fun j => ∫ x in U, infDist (G j x) K
  have lim : Tendsto (fun j => min (p j) (q j)) atTop (𝓝 0) := by
    have hu := hl.const_mul D
    rw [mul_zero] at hu
    exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu
      (fun _ => le_min (integral_nonneg fun _ => infDist_nonneg)
        (integral_nonneg fun _ => infDist_nonneg))
      (fun j => hD a r hr (f j) (G j) (hf j) (hg j) (ha j))
  obtain ⟨s,hss,sel⟩ := Elastic.Bridge.choose_phase p q lim
  have singled : ∃ W, Patch W ∧ Tendsto (fun j => ∫ x in U, infDist (G (s j) x) W)
      atTop (𝓝 0) := by
    rcases sel with h|h
    · exact ⟨_,hs,h⟩
    · exact ⟨_,ht,h⟩
  obtain ⟨W,hw,hlim⟩ := singled
  obtain ⟨V,hV,hx,hsub,t,Q,htt,hq⟩ := hw a r hr (f ∘ s) (G ∘ s)
    (fun j => hf (s j)) (fun j => hg (s j)) (fun j => ha (s j)) hlim
  exact ⟨V,hV,hx,hsub,s ∘ t,Q,hss.comp htt,hq⟩

local notation "Iop" => ContinuousLinearMap.id ℝ (E →L[ℝ] E)

theorem ordered_patch (hs : WeakSingleWell volume Iop)
    {A B : E →ₗ[ℝ] E} (hA : SPD A) (hB : SPD B)
    (hk : SmallPhaseHypothesis (orbit (relative hA B))) : Patch (orbit A ∪ orbit B) := by
  let D := hA.equiv.toContinuousLinearEquiv
  let H := (hA.equiv.symm.trans hB.equiv).toContinuousLinearEquiv
  let b₀ := stdOrthonormalBasis ℝ E
  have hw := (Elastic.Rigid.weak_iff_id volume _ (Elastic.MetricLink.dominates b₀)).mpr hs
  have hK : Patch (orbit (relative hA B)) := orbit_patch hs H
  have both := combine b₀ hk (proposition_five volume b₀ hk hw) (rotation_patch hs) hK
  apply both.pullback D ((nonempty_orbit A).mono subset_union_left)
  intro F hF
  rcases hF with h|⟨R,hR,rfl⟩
  · exact Or.inl (Elastic.Change.orbit_to_SO D _ h)
  · exact Or.inr ⟨R,hR,rfl⟩

theorem forward (hs : WeakSingleWell volume Iop)
    {A B : E →ₗ[ℝ] E} (hA : SPD A) (hB : SPD B)
    (h2 : 2 ≤ Module.finrank ℝ E) (h : Separated A B) (p : ℝ≥0∞) :
    ConnectedRigidity p (orbit A ∪ orbit B) := by
  apply connected_of_patch ((compact_orbit A).union (compact_orbit B))
    ((nonempty_orbit A).mono subset_union_left) density
  rcases small_phase_after_swap hA hB h h2 with hk | hk
  · exact ordered_patch hs hA hB hk
  · rw [union_comm]
    exact ordered_patch hs hB hA hk

end Elastic.Forward
end
