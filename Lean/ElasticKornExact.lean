import ElasticKorn
import ElasticCovExact

/-! The explicit exponent and an upper bound for the constant, using
    normalized averages as in the paper. -/
open MeasureTheory Metric Filter Set Module Elastic.Rank
open scoped RealInnerProductSpace Topology ENNReal NNReal
noncomputable section
namespace Elastic.Korn

theorem coeff_scale (n : ℕ) {K C a t : ℝ}
    (hk : 0 < K) (hc : 0 < C) (ha : 0 < a) (ht : 0 < t) :
    gainCoeff n K (t*C) a =
      gainCoeff n K C a * t ^ (1 + 1 / ((n:ℝ)+1) : ℝ) := by
  let d := (1/2 : ℝ) ^ n / (4*(2*K)^n)
  have hd : 0 < d := by unfold d; positivity
  have hy : 0 ≤ (2*C/a) / d := by positivity
  unfold gainCoeff
  rw [show 2*(t*C)/a = t*(2*C/a) by ring, mul_div_assoc t (2*C/a),
    Real.mul_rpow ht.le hy,Real.rpow_add ht,Real.rpow_one]
  ring

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]
local notation "B" => ball (0:E) 1
local notation "m" => μ.real (ball (0:E) 1)
local notation "nE" => finrank ℝ E

/-- A concrete bound with the exponent 1 + 1/(n+1) for the minimizing
    displacement. The coefficient no longer depends on the Haar mass. -/
theorem gain_average {C : ℝ≥0} {v : E → E} {Q : E →L[ℝ] E}
    (hv : LipschitzWith C v) (hz : (∫ x in B, v x ∂μ) = 0)
    (hq : Q ∈ SO E) (hmin : ∀ R ∈ SO E, (∫ x in B, ‖Q x - v x‖ ^ 2 ∂μ) ≤
      ∫ x in B, ‖R x - v x‖ ^ 2 ∂μ) :
    (⨍ x in B, ‖Q x - v x‖ ^ 2 ∂μ) ≤
      gainCoeff nE (1+(C:ℝ)) (4*2^nE) (1/((nE:ℝ)+2)) *
        ((⨍ x in B, ‖Q - fderiv ℝ v x‖ ^ 2 ∂μ) +
          ((C:ℝ)+1) * (⨍ x in B, infDist (fderiv ℝ v x) (SO E) ∂μ)) ^
            (1 + 1 / ((nE:ℝ)+1) : ℝ) := by
  have hm := mass μ
  obtain ⟨ν,hν,hl⟩ := law μ
  have hh := estimate (stdOrthonormalBasis ℝ E) hl
    (show 0 < m / ((nE:ℝ)+2) by positivity) (Elastic.Covariance.exact_isotropy μ)
    hv hz hq hmin
  have he : 0 ≤ defect μ C v Q :=
    add_nonneg (integral_nonneg fun _ => sq_nonneg _)
      (mul_nonneg (by positivity) (integral_nonneg fun _ => infDist_nonneg))
  rw [show 4*m⁻¹*2^nE = m⁻¹*(4*2^nE) by ring,
    show m⁻¹ * (m/((nE:ℝ)+2)) = 1/((nE:ℝ)+2) by rw [← mul_div_assoc,inv_mul_cancel₀ hm.ne'],
    NNReal.coe_add,NNReal.coe_one,coeff_scale nE (by positivity) (by positivity) (by positivity)
      (inv_pos.mpr hm)] at hh
  simp only [setAverage_eq,smul_eq_mul]
  apply (inv_mul_le_iff₀ hm).mpr
  refine hh.trans_eq ?_
  rw [mul_assoc m, mul_assoc (gainCoeff _ _ _ _), ← Real.mul_rpow (inv_nonneg.mpr hm.le) he]
  unfold defect
  rw [mul_add m⁻¹,mul_left_comm m⁻¹ ((C:ℝ)+1)]

end Elastic.Korn
