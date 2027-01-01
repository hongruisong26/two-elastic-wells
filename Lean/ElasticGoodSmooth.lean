import ElasticGoodChord
import Mathlib.Analysis.Calculus.Deriv.Mul
import Mathlib.Analysis.Calculus.Deriv.Add
import Mathlib.MeasureTheory.Integral.IntervalIntegral.FundThmCalculus

/-! The smooth-map step and L¹ approximation estimates on a clipped ball. -/
open MeasureTheory Metric Module Filter Set
open MeasureTheory.Measure
open scoped Topology ENNReal NNReal
noncomputable section
namespace Elastic.Good
variable {E V W : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]
  [NormedAddCommGroup V] [NormedSpace ℝ V] [CompleteSpace V]
  [NormedAddCommGroup W]

omit [MeasurableSpace E] [FiniteDimensional ℝ E] [BorelSpace E] [Measure.IsAddHaarMeasure μ] in
private theorem line_bound {f : E → V} {D : E → E →L[ℝ] V}
    {G : E → W} (hD : Continuous D) (hG : Continuous G)
    (hd : ∀ x ∈ ball (0:E) 1, HasFDerivAt f (D x) x)
    (hb : ∀ x ∈ ball (0:E) 1, ∀ u : E, ‖D x u‖ ≤ ‖u‖ * ‖G x‖)
    {x y : E} (hx : x ∈ ball (0:E) 1) (hy : y ∈ ball (0:E) 1) :
    ‖f y - f x‖ ≤ dist x y * ∫ t in Ioc (0:ℝ) 1, ‖G ((1-t) • x + t • y)‖ := by
  let a := fun t : ℝ => x + t • (y - x)
  have ha (t : ℝ) : a t = (1-t) • x + t • y := by
    unfold a
    rw [smul_sub, sub_smul, one_smul]
    abel
  have hmem (t : ℝ) (ht : t ∈ Icc (0:ℝ) 1) : a t ∈ ball (0:E) 1 := by
    rw [ha]
    exact convex_ball _ _ hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hder : ∀ t ∈ uIcc (0:ℝ) 1, HasDerivAt (fun s => f (a s)) (D (a t) (y-x)) t := by
    rw [uIcc_of_le zero_le_one]
    intro t ht
    have ht' : HasDerivAt a (y - x) t := by
      simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const (y - x)).const_add x
    exact (hd _ (hmem t ht)).comp_hasDerivAt t ht'
  have hc : Continuous (fun t => D (a t) (y-x)) := by unfold a; fun_prop
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt hder (hc.intervalIntegrable _ _)
  rw [intervalIntegral.integral_of_le zero_le_one] at he
  have h0 : a 0 = x := by simp [a]
  have h1 : a 1 = y := by simp [a]
  rw [h0, h1] at he
  rw [← he, ← integral_const_mul]
  refine (norm_integral_le_integral_norm _).trans ?_
  have hgi : Continuous (fun t : ℝ => ‖G ((1-t) • x + t • y)‖) := by fun_prop
  apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
    ((hgi.integrableOn_Icc.mono_set Ioc_subset_Icc_self).const_mul _)
  filter_upwards [ae_restrict_mem measurableSet_Ioc] with t ht
  have ht' := hb _ (hmem t (Ioc_subset_Icc_self ht)) (y-x)
  rw [← dist_eq_norm, dist_comm y x, ha] at ht'
  simpa only [ha] using ht'

omit [FiniteDimensional ℝ E] [Measure.IsAddHaarMeasure μ] in
theorem smooth_lines {f : E → V} {D : E → E →L[ℝ] V}
    {G : E → W} (hD : Continuous D) (hG : Continuous G)
    (hd : ∀ x ∈ ball (0:E) 1, HasFDerivAt f (D x) x)
    (hb : ∀ x ∈ ball (0:E) 1, ∀ u : E, ‖D x u‖ ≤ ‖u‖ * ‖G x‖) :
    ChordMajorant μ f (fun z => ‖G z‖) := by
  have hz : ∀ᵐ z : E × E ∂(μ.restrict (ball (0:E) 1)).prod (μ.restrict (ball (0:E) 1)),
      z.1 ∈ ball (0:E) 1 ∧ z.2 ∈ ball (0:E) 1 :=
    (quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_ball)).and
      (quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_ball))
  filter_upwards [hz] with z hz
  exact line_bound hD hG hd hb hz.1 hz.2

end Elastic.Good
