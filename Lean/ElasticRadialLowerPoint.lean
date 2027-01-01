import ElasticEnergy
import ElasticCovExact

open MeasureTheory Filter Set Metric Topology Module Elastic.Radial
open Elastic.Rank
open scoped RealInnerProductSpace NNReal ENNReal
noncomputable section
namespace Elastic.RadialTest

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ]
    [Fintype ι] (b : OrthonormalBasis ι ℝ E)
local notation "B" => ball (0:E) 1
local notation "N" => (finrank ℝ E : ℝ)

omit [MeasurableSpace E] [BorelSpace E] in
/-- On the closed unit ball the error in the squared length is at most
    (L+1) times the distance to the rotation group. No measurable choice
    of a nearest rotation is needed. -/
theorem length_error {F : E →L[ℝ] E} {L : ℝ≥0} (hf : ‖F‖ ≤ L)
    {x : E} (hx : ‖x‖ ≤ 1) :
    |‖F x‖ ^ 2 - ‖x‖ ^ 2| ≤ ((L:ℝ)+1) * infDist F (SO E) := by
  obtain ⟨Q,hQ,hd⟩ := compact_SO.exists_infDist_eq_dist Elastic.Sign.SO_nonempty F
  have hx' : ‖F x‖ ≤ (L:ℝ) :=
    (F.le_of_opNorm_le hf x).trans (mul_le_of_le_one_right L.coe_nonneg hx)
  have hb : |‖F x‖ - ‖x‖| ≤ infDist F (SO E) := by
    rw [hd,dist_eq_norm]
    have h := abs_norm_sub_norm_le (F x) (Q x)
    rw [hQ.2] at h
    exact h.trans (((F-Q).le_opNorm x).trans
      (mul_le_of_le_one_right (norm_nonneg _) hx))
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _))]
  exact mul_le_mul (add_le_add hx' hx) hb (abs_nonneg _) (by positivity)

omit [MeasurableSpace E] [BorelSpace E] in
theorem pointwise {F : E →L[ℝ] E} {L : ℝ≥0} (hf : ‖F‖ ≤ L)
    {x : E} (hx : ‖x‖ ≤ 1) (y : E) :
    (1 - ‖x‖ ^ 2)*N - ‖x‖^2 - ‖y‖^2 ≤
      ((1 - ‖x‖^2)*(∑ i, ‖F (b i)‖^2) - 2*⟪F x,y⟫) +
        ((N+1)*((L:ℝ)+1))*infDist F (SO E) := by
  let D := ((L:ℝ)+1)*infDist F (SO E)
  have hd : 0 ≤ D := mul_nonneg (by positivity) infDist_nonneg
  have hcols : N - (∑ i, ‖F (b i)‖^2) ≤ N * D := by
    have h : (∑ i, (1 - ‖F (b i)‖^2)) ≤ ∑ _i : ι, D := by
      apply Finset.sum_le_sum
      intro i _
      have hc := (abs_le.mp (length_error hf (b.orthonormal.1 i).le)).1
      rw [b.orthonormal.1,one_pow] at hc
      unfold D
      linarith only [hc]
    rw [Finset.sum_sub_distrib,Finset.sum_const,Finset.sum_const,
      Finset.card_univ,nsmul_eq_mul,nsmul_eq_mul,mul_one] at h
    rwa [finrank_eq_card_basis b.toBasis]
  have hW : 0 ≤ 1 - ‖x‖ ^ 2 := sub_nonneg.mpr (pow_le_one₀ (norm_nonneg _) hx)
  have hi := mul_le_mul_of_nonneg_left hcols hW
  have h2 : ‖F x‖ ^ 2 - ‖x‖ ^ 2 ≤ D := (abs_le.mp (length_error hf hx)).2
  have hy := sq_nonneg ‖F x - y‖
  rw [norm_sub_sq_real] at hy
  have hn : 0 ≤ ‖x‖^2 * N * D := by positivity
  rw [mul_assoc (N+1)]
  change _ ≤ _ + (N+1)*D
  linarith only [h2,hy,hi,hn]

end Elastic.RadialTest
