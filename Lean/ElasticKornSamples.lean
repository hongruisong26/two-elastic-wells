import ElasticKornCompact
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
  {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
  {Q : E →L[ℝ] E} {v : E → E}


omit [IsProbabilityMeasure ν] [Measure.IsAddHaarMeasure μ] in
theorem sample_iso [DecidableEq ι] (hl : ν.map X = (μ B)⁻¹ • U)
    {c : ℝ} (iso : ∀ e f : E, (∫ x in B, ⟪x,e⟫ * ⟪x,f⟫ ∂μ) = c * ⟪e,f⟫)
    (i j : ι) :
    (∫ p, ⟪b i,X p⟫ * ⟪b j,X p⟫ ∂ν) = if i = j then m⁻¹ * c else 0 := by
  have hc : Continuous (fun x => ⟪b i,x⟫ * ⟪b j,x⟫) := by fun_prop
  rw [pull hl hc,smul_eq_mul]
  have swap (x : E) : ⟪b i,x⟫ * ⟪b j,x⟫ = ⟪x,b i⟫ * ⟪x,b j⟫ := by
    rw [real_inner_comm x (b i),real_inner_comm x (b j)]
  simp only [swap,iso]
  by_cases h : i=j
  · subst j
    simp [b.orthonormal.1]
  · rw [ite_eq_right h,b.orthonormal.2 h,mul_zero,mul_zero]

omit [IsProbabilityMeasure ν] in
theorem sample_min (hl : ν.map X = (μ B)⁻¹ • U)
    (hv : Continuous v) (hq : Q ∈ SO E)
    (hmin : ∀ R ∈ SO E, (∫ x in B, ‖Q x - v x‖ ^ 2 ∂μ) ≤
      ∫ x in B, ‖R x - v x‖ ^ 2 ∂μ)
    (i j : ι) (hij : i ≠ j) (t : ℝ) :
    (∫ p, pairCost ⟪Q (b i),Q (X p)-v (X p)⟫ ⟪Q (b j),Q (X p)-v (X p)⟫
      ⟪b i,X p⟫ ⟪b j,X p⟫ 0 ∂ν) ≤
      ∫ p, pairCost ⟪Q (b i),Q (X p)-v (X p)⟫ ⟪Q (b j),Q (X p)-v (X p)⟫
        ⟪b i,X p⟫ ⟪b j,X p⟫ t ∂ν := by
  have hc (s : ℝ) : Continuous (fun x => pairCost ⟪Q (b i), Q x-v x⟫
      ⟪Q (b j), Q x-v x⟫ ⟪b i,x⟫ ⟪b j,x⟫ s) := by
    unfold pairCost
    fun_prop
  rw [pull hl (hc 0),pull hl (hc t),smul_eq_mul,smul_eq_mul]
  exact mul_le_mul_of_nonneg_left (pair_minimum μ b hv hq hmin i j hij t)
    (inv_nonneg.mpr measureReal_nonneg)

def defect (μ : Measure E) (C : ℝ≥0) (v : E → E) (Q : E →L[ℝ] E) : ℝ :=
  (∫ x in B, ‖Q - fderiv ℝ v x‖ ^ 2 ∂μ) +
    ((C:ℝ)+1) * (∫ x in B, infDist (fderiv ℝ v x) (SO E) ∂μ)

theorem sample_chord (hl : ν.map X = (μ B)⁻¹ • U) {C : ℝ≥0}
    (hv : LipschitzWith C v) (hq : Q ∈ SO E) :
    (∫ z, |⟪Q (X z.2 - X z.1),(Q (X z.2) - v (X z.2)) - (Q (X z.1) - v (X z.1))⟫|
      ∂ν.prod ν) ≤ (4*m⁻¹ * 2 ^ finrank ℝ E) * defect μ C v Q := by
  have hc : Continuous (fun z : E × E =>
      |⟪Q (z.2 - z.1),(Q z.2 - v z.2) - (Q z.1 - v z.1)⟫|) := by
    have hv' := hv.continuous
    fun_prop
  rw [pullPair hl hc]
  have hm := mass μ
  refine (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
    (Elastic.Covariance.chord μ hv hq) (inv_nonneg.mpr hm.le))
      (inv_nonneg.mpr hm.le)).trans_eq ?_
  unfold defect
  field_simp

end Elastic.Korn
