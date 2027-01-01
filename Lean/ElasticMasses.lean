import ElasticPull
import ElasticProposition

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

omit [MeasurableSpace E] [BorelSpace E] [Nontrivial E] in
theorem phase_cost (hk : SmallPhaseHypothesis K) :
    ∃ L : ℝ, 0 ≤ L ∧ ∀ F, error J K F ≤ ‖J‖ * infDist F (SO E ∪ K) ∧
      infDist F (SO E) ≤ error J K F + L * phase J K F ∧
      infDist F K ≤ error J K F + L * (1 - phase J K F) := by
  have hu : (SO E ∪ K).Nonempty := hk.1.mono subset_union_right
  have hc : IsCompact (SO E ∪ K) := compact_SO.union hk.2.1
  obtain ⟨P,hP⟩ := hc.exists_bound_of_continuousOn (f := id) continuousOn_id
  obtain ⟨R,hR⟩ := (Elastic.Sign.SO_nonempty : (SO E).Nonempty)
  obtain ⟨S,hS⟩ := hk.1
  have hp : 0 ≤ P := (norm_nonneg R).trans (hP R (Or.inl hR))
  refine ⟨P+P,add_nonneg hp hp,?_⟩
  intro F
  constructor
  · obtain ⟨A,ha,hd⟩ := hc.exists_infDist_eq_dist hu F
    apply (infDist_le_dist_of_mem (x := J F) (mem_image_of_mem J ha)).trans
    rw [dist_eq_norm,← map_sub,hd,dist_eq_norm]
    exact (Elastic.MetricLink.encode b).le_opNorm _
  obtain ⟨_,A,hA,ha,_⟩ := assigned_image J (Elastic.MetricLink.dominates b) hk
    (L := max P ‖F‖) (fun x hx => le_max_of_le_left (hP x hx)) F (le_max_right ..)
  have hu' : A ∈ SO E ∪ K := hA.imp And.left And.left
  have hs {W : Set (E →L[ℝ] E)} {D} (hd : D ∈ W) (hw : W ⊆ SO E ∪ K) :
      infDist F W ≤ error J K F + (P+P) := by
    apply (infDist_le_dist_of_mem hd).trans
    apply (dist_triangle F A D).trans
    rw [dist_eq_norm,dist_eq_norm]
    exact add_le_add ha ((norm_sub_le ..).trans (add_le_add (hP A hu') (hP D (hw hd))))
  rcases hA with h | h
  · rw [h.2,mul_zero,add_zero,sub_zero,mul_one]
    exact ⟨(infDist_le_dist_of_mem h.1).trans (by rwa [dist_eq_norm]),
      hs hS subset_union_right⟩
  · rw [h.2,sub_self,mul_zero,add_zero,mul_one]
    exact ⟨hs hR subset_union_left,
      (infDist_le_dist_of_mem h.1).trans (by rwa [dist_eq_norm])⟩

omit [Nontrivial E] in
theorem distance_masses (hk : SmallPhaseHypothesis K)
    (tail : TailEstimate volume b K) :
    ∃ D : ℝ, ∀ (a : E) (r : ℝ), 0 < r →
      ∀ (f : E → E) (G : E → E →L[ℝ] E),
        IntegrableOn f (ball a r) → IntegrableOn G (ball a r) →
        Nonempty (ApproxOn volume (ball a r) f G) →
        min (∫ x in ball a r, infDist (G x) (SO E)) (∫ x in ball a r, infDist (G x) K)
          ≤ D * (∫ x in ball a r, infDist (G x) (SO E ∪ K)) := by
  obtain ⟨L,hl,H⟩ := phase_cost b hk
  obtain ⟨T,C,ht,hc,h⟩ := tail
  refine ⟨(1+L*C)*‖J‖,?_⟩
  intro a r hr f G hf hg ha
  let U := ball a r
  let _ : IsFiniteMeasure (volume.restrict U) :=
    ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  let d := fun x => error J K (G x)
  let χ := fun x => phase J K (G x)
  have id : IntegrableOn d U := error_integrable J K hg
  have ic : IntegrableOn χ U := phase_integrable J K hg
  have ix : IntegrableOn (fun x => 1 - χ x) U := (integrable_const _).sub ic
  have ie : IntegrableOn (fun x => max (d x - T) 0) U :=
    (id.sub (integrable_const T)).sup (integrable_const 0)
  have less : min (∫ x in U, χ x) (∫ x in U, 1-χ x) ≤ C * (∫ x in U, d x) := by
    apply (h a r hr f G hf hg ha).trans
    apply mul_le_mul_of_nonneg_left _ hc.le
    exact integral_mono ie id (fun _ => max_le (sub_le_self _ ht.le) infDist_nonneg)
  have cmp {W : Set (E →L[ℝ] E)} (hw : W.Nonempty) {p : E → ℝ}
      (ip : IntegrableOn p U) (bd : ∀ x, infDist (G x) W ≤ d x + L * p x)
      (sm : (∫ x in U, p x) ≤ C * (∫ x in U, d x)) :
      (∫ x in U, infDist (G x) W) ≤ (1+L*C)*‖J‖ * (∫ x in U, infDist (G x) (SO E ∪ K)) := by
    have cut := integral_mono (Elastic.Bridge.distance_integrable hg hw)
      (show IntegrableOn (fun x => d x + L * p x) U volume from id.add (ip.const_mul L)) bd
    rw [integral_add id (ip.const_mul L),integral_const_mul] at cut
    have hU : (SO E ∪ K).Nonempty := hk.1.mono subset_union_right
    have est : (∫ x in U, d x) ≤ ‖J‖ * (∫ x in U, infDist (G x) (SO E ∪ K)) := by
      rw [← integral_const_mul]
      exact integral_mono id ((Elastic.Bridge.distance_integrable hg hU).const_mul _)
        (fun x => (H _).1)
    rw [mul_assoc]
    apply le_trans _ (mul_le_mul_of_nonneg_left est (by positivity : 0 ≤ 1+L*C))
    linarith only [cut,mul_le_mul_of_nonneg_left sm hl]
  rcases min_le_iff.mp less with h₀ | h₁
  · exact (min_le_left ..).trans (cmp Elastic.Sign.SO_nonempty ic (fun _ => (H _).2.1) h₀)
  · exact (min_le_right ..).trans (cmp hk.1 ix (fun _ => (H _).2.2) h₁)

end Elastic.Forward
end
