import ElasticPiola
import ElasticRadialJoined
import ElasticPairFinish
import ElasticRadialTest
import ElasticDirectSquare

open Filter Elastic.Radial MeasureTheory Metric Set Module Elastic.Rank
open scoped RealInnerProductSpace Topology ENNReal NNReal
noncomputable section
namespace Elastic.Direct
open Elastic.Piola
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
  {ι : Type*} [Fintype ι] [DecidableEq ι] (b : OrthonormalBasis ι ℝ E)

local notation "B" => ball (0:E) 1
local notation "nE" => (finrank ℝ E : ℝ)
variable {K L : ℝ≥0} {v w : E → E}

variable [MeasurableSpace E] [BorelSpace E] (μ : Measure E) [Measure.IsAddHaarMeasure μ]

local notation "mB" => μ.real (ball (0:E) 1)
local notation "dE" => (fun v : E → E => ∫ x in B, infDist (fderiv ℝ v x) (SO E) ∂μ)

open Elastic.RadialTest
local notation "N" => (Fintype.card ι : ℝ)
variable {D : ℝ}

variable [Nontrivial E]

/-- Lower bound on the squared norm of the *unweighted* mean gradient.
No quantitative rigidity theorem is used here. -/
theorem gradient (L : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : E → E, LipschitzWith L v →
      (∫ x in B, v x ∂μ) = 0 →
      nE * mB^2 ≤ (∑ i, ‖∫ x in B, fderiv ℝ v x (b i) ∂μ‖^2) + C * dE v := by
  have hp : PiolaTest b μ := fun hv hg h => Elastic.Piola.piola b μ hv hg h
  obtain ⟨P,hP,pr⟩ := Elastic.RadialTest.projection μ b L hp
  obtain ⟨D,hD,h⟩ := cof_dist b L
  let U := N*D*(3*((nE+2)*((L:ℝ)*mB)))
  have hu : 0 ≤ U := by unfold U; positivity
  refine ⟨(nE+2)^2 * P + N*U,by positivity,?_⟩
  intro v hv hz
  have hsum := Finset.sum_le_sum (s := Finset.univ)
    (fun i _ => column_square b μ hD h hp hv i)
  rw [← Finset.mul_sum,Finset.sum_add_distrib,Finset.sum_const,Finset.card_univ,
    nsmul_eq_mul] at hsum
  have hmul := mul_le_mul_of_nonneg_left (pr v hv hz) (sq_nonneg (nE+2))
  rw [show (nE+2)^2 * (nE * (mB / (nE+2))^2) = nE * mB^2 by
    field_simp] at hmul
  unfold U
  linarith only [hmul,hsum]

/-- The L² gradient deficit relative to one proper rotation is bounded
by the integral of the distance to SO, for every fixed Lipschitz bound. -/
theorem rotation_energy : Elastic.Single.RotationEnergy μ := by
  intro L
  let b₀ := stdOrthonormalBasis ℝ E
  obtain ⟨D,hD,h⟩ := gradient b₀ μ L
  obtain ⟨C,hC,hc⟩ := Elastic.PairGain.finish μ b₀ L D hD
  refine ⟨C,hC,?_⟩
  intro v hv
  obtain ⟨d,hl,hz⟩ := Elastic.Single.translate μ hv
  apply hc v hv
  have ht := h _ hl hz
  simpa only [fderiv_sub_const] using ht

end Elastic.Direct
end
