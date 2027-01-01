import ElasticKornSamples
import ElasticCovChord
import ElasticKornPoincare
import ElasticCov
import ElasticUniform

open MeasureTheory Metric Filter Set Module Elastic.Rank Elastic.Analysis Elastic.Variation
open scoped RealInnerProductSpace Topology ENNReal NNReal
noncomputable section
namespace Elastic.Korn

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]

local notation "B" => ball (0:E) 1
local notation "W" => closedBall (0:E) 1
local notation "X" => (Subtype.val : Subtype (fun x : E => x ∈ closedBall (0:E) 1) → E)

local notation "m" => μ.real (ball (0:E) 1)
local notation "U" => μ.restrict (ball (0:E) 1)

variable {ν : Measure (Subtype (fun x : E => x ∈ closedBall (0:E) 1))} [IsProbabilityMeasure ν]
  {ι : Type*} [Fintype ι]
  {Q : E →L[ℝ] E} {v : E → E}


/-- Transport the displacement estimate back to unnormalized Haar measure. -/
theorem estimate [DecidableEq ι] [Nontrivial E] (b : OrthonormalBasis ι ℝ E)
    (hl : ν.map X = (μ B)⁻¹ • U)
    {c : ℝ} (hc : 0 < c) (iso : ∀ e f : E, (∫ x in B, ⟪x,e⟫ * ⟪x,f⟫ ∂μ) = c * ⟪e,f⟫)
    {C : ℝ≥0} (hv : LipschitzWith C v) (hz : (∫ x in B, v x ∂μ) = 0)
    (hq : Q ∈ SO E) (hmin : ∀ R ∈ SO E, (∫ x in B, ‖Q x - v x‖ ^ 2 ∂μ) ≤
      ∫ x in B, ‖R x - v x‖ ^ 2 ∂μ) :
    (∫ x in B, ‖Q x - v x‖ ^ 2 ∂μ) ≤
      m * gainCoeff (finrank ℝ E) ((1+C:ℝ≥0):ℝ) (4*m⁻¹*2^finrank ℝ E) (m⁻¹*c) *
      defect μ C v Q ^ (1 + 1 / ((finrank ℝ E : ℝ) + 1) : ℝ) := by
  have hm := mass μ
  let u := fun x => Q x - v x
  have hq' : LipschitzWith 1 Q := by
    apply LipschitzWith.of_dist_le_mul
    intro x y
    rw [dist_eq_norm,← map_sub,hq.2,NNReal.coe_one,one_mul,dist_eq_norm]
  have hu : LipschitzWith (1+C) u := hq'.sub hv
  have hx : Isometry X := by intro x y; rfl
  have bx (p : ↥W) : ‖X p‖ ≤ 1 := by
    simpa only [mem_closedBall,dist_zero_right] using p.property
  have mx : (∫ p, X p ∂ν) = 0 := by
    change (∫ p, id (X p) ∂ν) = 0
    rw [pull hl continuous_id]
    change m⁻¹ • (∫ x in B, x ∂μ) = 0
    rw [Elastic.Covariance.center μ,smul_zero]
  have mu : (∫ p, u (X p) ∂ν) = 0 := by
    rw [pull hl hu.continuous]
    unfold u
    rw [integral_sub (ci Q.continuous) (ci hv.continuous),hz,sub_zero]
    change m⁻¹ • (∫ x in B, Q (id x) ∂μ) = 0
    rw [ContinuousLinearMap.integral_comp_comm Q (ci continuous_id)]
    change m⁻¹ • Q (∫ x in B, x ∂μ) = 0
    rw [Elastic.Covariance.center μ,map_zero,smul_zero]
  have he : 0 ≤ defect μ C v Q :=
    add_nonneg (integral_nonneg fun _ => sq_nonneg _)
      (mul_nonneg (by positivity) (integral_nonneg fun _ => infDist_nonneg))
  let _ : CompactSpace (↥W) := isCompact_iff_compactSpace.mp (isCompact_closedBall (0:E) 1)
  let _ : Nonempty (↥W) := ⟨⟨0,mem_closedBall_self zero_le_one⟩⟩
  have hh := compact_gain b hx bx hq (by positivity : 0 < ((1+C:ℝ≥0):ℝ)) hu
    mx mu (show 0 < m⁻¹ * c by positivity) (show 0 ≤ 4*m⁻¹*2^finrank ℝ E by positivity)
    he (sample_iso b hl iso) (sample_min b hl hv.continuous hq hmin) (lower hl)
    (sample_chord hl hv hq)
  rw [pull hl (show Continuous (fun x => ‖u x‖ ^ 2) from hu.continuous.norm.pow 2),smul_eq_mul,inv_mul_le_iff₀ hm] at hh
  exact hh.trans_eq (mul_assoc _ _ _).symm

end Elastic.Korn
