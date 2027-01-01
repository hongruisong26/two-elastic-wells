import ElasticLocality
import ElasticRescale
import ElasticEnergy

open MeasureTheory Metric Filter Set Module Elastic.Rank Elastic.Good Elastic.Radial
open scoped Topology ENNReal NNReal
noncomputable section
namespace Elastic.Rigid

/-- A scalar Cauchy--Schwarz estimate on any finite measure space.
    The total mass is kept explicit, since no normalization of Haar
    measure is imposed. -/
theorem integral_le_root {X : Type*} [MeasurableSpace X]
    {ν : Measure X} [IsFiniteMeasure ν] {g : X → ℝ} (hi : Integrable g ν)
    (hn : ∀ x, 0 ≤ g x) (hs : Integrable (fun x => g x ^ 2) ν) :
    (∫ x, g x ∂ν) ≤ √(ν.real univ) * √(∫ x, g x ^ 2 ∂ν) := by
  have hg : MemLp g (ENNReal.ofReal 2) ν := by
    rw [ENNReal.ofReal_ofNat]
    exact (memLp_two_iff_integrable_sq hi.aestronglyMeasurable).mpr hs
  have hh := integral_mul_le_Lp_mul_Lq_of_nonneg Real.HolderConjugate.two_two
    (Eventually.of_forall fun _ => zero_le_one) (Eventually.of_forall hn)
    (memLp_const (1 : ℝ)) hg
  simpa only [one_mul, Real.rpow_two, one_pow, integral_const, smul_eq_mul,
    mul_one, Real.sqrt_eq_rpow] using hh

/-- A quantitative bound for the cost of replacing a field G by D, when D
    is bounded and the fields agree away from a small exceptional set. -/
theorem replacement_error {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y]
    {ν : Measure X} [IsFiniteMeasure ν] {G D : X → Y}
    (ig : Integrable G ν) (id' : Integrable D ν)
    {K : Set Y} (hk : IsCompact K) (hne : K.Nonempty)
    {C T : ℝ} (hc : 0 ≤ C)
    (bounded : ∀ x, ‖D x‖ ≤ C) (target : ∀ Q ∈ K, ‖Q‖ ≤ 1)
    {S : Set X} (hm : MeasurableSet S) (he : ∀ᵐ x ∂ν, x ∉ S → D x = G x)
    (hS : ν.real S ≤ T * ∫ x, infDist (G x) K ∂ν) :
    (∫ x, ‖G x - D x‖ ∂ν) ≤
      (1 + (1+C)*T) * (∫ x, infDist (G x) K ∂ν) := by
  have ik := Elastic.Bridge.distance_integrable ig hne
  have is' := (integrable_const (μ := ν) (1+C)).indicator hm
  have h : (∫ x, ‖G x - D x‖ ∂ν) ≤
      ∫ x, infDist (G x) K + S.indicator (fun _ => 1+C) x ∂ν := by
    apply integral_mono_ae (ig.sub id').norm (ik.add is')
    filter_upwards [he] with x hx
    change ‖G x - D x‖ ≤ infDist (G x) K + S.indicator (fun _ => 1+C) x
    by_cases hxs : x ∈ S
    · rw [indicator_of_mem hxs]
      obtain ⟨Q,hQ,hd⟩ := hk.exists_infDist_eq_dist hne (G x)
      rw [hd,dist_eq_norm]
      exact (norm_sub_le_norm_sub_add_norm_sub _ Q _).trans
        (add_le_add le_rfl ((norm_sub_le _ _).trans (add_le_add (target Q hQ) (bounded x))))
    · rw [indicator_of_notMem hxs, hx hxs, sub_self, norm_zero, add_zero]
      exact infDist_nonneg
  rw [integral_add ik is',integral_indicator_const _ hm,smul_eq_mul] at h
  linarith only [h, mul_le_mul_of_nonneg_right hS (show 0 ≤ 1+C by positivity)]

/-- Distance to a nonempty set is one-Lipschitz, also after integration. -/
theorem distance_transfer {X Y : Type*} [MeasurableSpace X] [NormedAddCommGroup Y]
    {ν : Measure X} [IsFiniteMeasure ν] {G D : X → Y}
    (ig : Integrable G ν) (id' : Integrable D ν) {K : Set Y} (hne : K.Nonempty) :
    (∫ x, infDist (D x) K ∂ν) ≤
      (∫ x, infDist (G x) K ∂ν) + (∫ x, ‖G x - D x‖ ∂ν) := by
  have igd : Integrable (fun x => ‖G x - D x‖) ν := (ig.sub id').norm
  rw [← integral_add (Elastic.Bridge.distance_integrable ig hne) igd]
  apply integral_mono (Elastic.Bridge.distance_integrable id' hne)
    ((Elastic.Bridge.distance_integrable ig hne).add (ig.sub id').norm)
  intro x
  change infDist (D x) K ≤ infDist (G x) K + ‖G x - D x‖
  rw [← dist_eq_norm,dist_comm]
  exact infDist_le_infDist_add_dist

end Elastic.Rigid
