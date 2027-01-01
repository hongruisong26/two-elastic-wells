import ElasticKornEstimate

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


variable (μ) [Nontrivial E]

/-- Superlinear displacement for a centered Lipschitz map and a rotation
    minimizing its squared displacement. All integrals refer to the same
    (possibly unnormalized) Haar measure. The proof gives
    γ = 1 / (2 * (finrank ℝ E + 1)). -/
theorem gain (C : ℝ≥0) :
    ∃ H γ : ℝ, 0 < H ∧ 0 < γ ∧
      ∀ v : E → E, LipschitzWith C v → (∫ x in B, v x ∂μ) = 0 →
        ∀ Q ∈ SO E, (∀ R ∈ SO E,
          (∫ x in B, ‖Q x - v x‖ ^ 2 ∂μ) ≤ ∫ x in B, ‖R x - v x‖ ^ 2 ∂μ) →
          (∫ x in B, ‖Q x - v x‖ ^ 2 ∂μ) ≤
            H * ((∫ x in B, ‖Q - fderiv ℝ v x‖ ^ 2 ∂μ) +
              ((C:ℝ)+1) * (∫ x in B, infDist (fderiv ℝ v x) (SO E) ∂μ)) ^ (1+2*γ) := by
  obtain ⟨ν,hν,hl⟩ := law μ
  obtain ⟨c,hc,iso⟩ := Elastic.Covariance.isotropy μ
  have hm := mass μ
  let H := m * gainCoeff (finrank ℝ E) ((1+C:ℝ≥0):ℝ) (4*m⁻¹*2^finrank ℝ E) (m⁻¹*c)
  let γ := (1 / ((finrank ℝ E : ℝ) + 1)) / 2
  refine ⟨H,γ,by unfold H gainCoeff; positivity,by unfold γ; positivity,?_⟩
  intro v hv hz Q hq hmin
  rw [show 1+2*γ = 1 + 1/((finrank ℝ E : ℝ)+1) by unfold γ; ring]
  exact estimate (stdOrthonormalBasis ℝ E) hl hc iso hv hz hq hmin

end Elastic.Korn
