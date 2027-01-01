import ElasticRadialLower
import ElasticDirectTesting
import ElasticPairGain
import ElasticPairChord

open MeasureTheory Filter Set Metric Topology Module Elastic.Rank
open scoped RealInnerProductSpace NNReal ENNReal
noncomputable section
namespace Elastic.RadialTest

variable {E ι : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
    (μ : Measure E) [Measure.IsAddHaarMeasure μ]
local notation "B" => ball (0:E) 1
local notation "N" => (finrank ℝ E : ℝ)
local notation "M" => μ.real (ball (0:E) 1)

/-- Centering bounds the value at the origin by the Lipschitz constant,
    with no need to normalize the Haar measure. -/
theorem center_bound {v : E → E} {L : ℝ≥0} (hv : LipschitzWith L v)
    (hz : (∫ x in B, v x ∂μ) = 0) : ‖v 0‖ ≤ (L:ℝ) := by
  have hm : 0 < M :=
    ENNReal.toReal_pos (measure_ball_pos μ _ zero_lt_one).ne' measure_ball_lt_top.ne
  have iv := Elastic.PairGain.ci μ hv.continuous
  have ic : IntegrableOn (fun _ : E => v 0) B μ := integrableOn_const measure_ball_lt_top.ne
  have he : (∫ x in B, v 0 - v x ∂μ) = M • v 0 := by
    rw [integral_sub ic iv,hz,sub_zero,setIntegral_const]
  apply (mul_le_mul_iff_right₀ hm).mp
  calc
    M * ‖v 0‖ = ‖∫ x in B, v 0 - v x ∂μ‖ := by
      rw [he,norm_smul,Real.norm_of_nonneg hm.le]
    _ ≤ ∫ x in B, ‖v 0 - v x‖ ∂μ := norm_integral_le_integral_norm _
    _ ≤ ∫ _x in B, (L:ℝ) ∂μ := by
      apply integral_mono_ae (ic.sub iv).norm (integrableOn_const measure_ball_lt_top.ne)
      filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
      rw [mem_ball,dist_zero_right] at hx
      exact (hv.norm_sub_le 0 x).trans
        (mul_le_of_le_one_right L.coe_nonneg (by rw [zero_sub,norm_neg]; exact hx.le))
    _ = _ := by rw [setIntegral_const,smul_eq_mul]

variable [Nontrivial E] [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ E)

/-- A lower bound on the sum of squared first moments. One uniform
    constant works for all centered maps with the prescribed Lipschitz
    bound. The sole testing input is the cofactor identity. -/
theorem projection (L : ℝ≥0) (h : Elastic.Direct.PiolaTest b μ) :
    ∃ D : ℝ, 0 < D ∧ ∀ v : E → E, LipschitzWith L v →
      (∫ x in B, v x ∂μ) = 0 →
      N * (M / (N + 2)) ^ 2 ≤
        (∑ i, ‖∫ x in B, ⟪x,b i⟫ • v x ∂μ‖ ^ 2) +
          D * (∫ x in B, infDist (fderiv ℝ v x) (SO E) ∂μ) := by
  obtain ⟨T,hT,ht⟩ := Elastic.Direct.cof_dist b L
  let A := (Fintype.card ι:ℝ) * T * (2*((L:ℝ)+L)+L)
  let K := A + (N+1)*((L:ℝ)+1)
  let P := 4*M*2^finrank ℝ E*((L:ℝ)+1)
  let R := K + P
  have hm : 0 ≤ M := measureReal_nonneg
  have hA : 0 ≤ A := by unfold A; positivity
  have hK : 0 < K := by unfold K; positivity
  have hP : 0 ≤ P := by unfold P; positivity
  have hR : 0 < R := add_pos_of_pos_of_nonneg hK hP
  refine ⟨(1+M)*R,by positivity,?_⟩
  intro v hv hz
  let d := ∫ x in B, infDist (fderiv ℝ v x) (SO E) ∂μ
  have hd : 0 ≤ d := integral_nonneg fun _ => infDist_nonneg
  have hc := Elastic.Direct.tested b μ hT ht h hv hv (center_bound μ hv hz)
  simp only [real_inner_self_eq_norm_sq] at hc
  have hlow := lower μ b hv (abs_le.mp hc).2
  have h₁ : (∫ x in B, ‖x‖ ^ 2 ∂μ) ≤ (∫ x in B, ‖v x‖ ^ 2 ∂μ) + R*d := by
    refine hlow.trans (add_le_add le_rfl ?_)
    change A*d + (N+1)*((L:ℝ)+1)*d ≤ R*d
    rw [← add_mul]
    exact mul_le_mul_of_nonneg_right (le_add_of_nonneg_right hP) hd
  have h₂ := (Elastic.PairGain.expansion μ hv).trans
    (mul_le_mul_of_nonneg_right (show P ≤ R from le_add_of_nonneg_left hK.le) hd)
  rw [mul_assoc (1+M)]
  exact Elastic.PairGain.gain μ b hv hz h₁ h₂

end Elastic.RadialTest
