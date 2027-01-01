import ElasticKorn
import ElasticFJM

/-! The main criterion. The sole analytic input to main_from_FJM is the
unit-ball case of Friesecke--James--Müller, Theorem 3.1. It is an ordinary
Lean hypothesis. The statement of Criterion is in ElasticFJM. -/

open MeasureTheory Metric Set Elastic.Rank Elastic.Forward Elastic.Radial
open scoped ENNReal NNReal
noncomputable section
namespace Elastic.Single
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]
local notation "Iop" => ContinuousLinearMap.id ℝ (E →L[ℝ] E)

/-- The gradient estimate for an arbitrary rotation yields both estimates
at one displacement-minimizing rotation, uniformly at each Lipschitz bound. -/
theorem single_well (he : RotationEnergy μ) : WeakSingleWell μ Iop :=
  assemble μ he (fun C => Elastic.Korn.gain μ C)

/-- Both estimates for maps admitting strong approximation.
The weak-to-strong step is supplied separately by Elastic.Density.approx. -/
theorem sobolev_ball {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (h : FJM b) {K : Set (E →L[ℝ] E)} (hk : SmallPhaseHypothesis K) :
    Elastic.BallEstimate.OnSubballs volume b K ∧
    Elastic.BallEstimate.TailEstimate volume b K := by
  have hs := (Elastic.Rigid.weak_iff_id volume _ (Elastic.MetricLink.dominates b)).mpr
    (single_well volume (energy_of_fjm b h))
  exact ⟨Elastic.BallEstimate.all_subballs volume b hk hs,
    Elastic.BallEstimate.proposition_five volume b hk hs⟩

variable {n : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin n)

theorem main_from_energy (h2 : 2 ≤ n) (h : RotationEnergy (volume : Measure V)) :
    Criterion n := by
  have : NeZero n := ⟨by omega⟩
  intro A B ha hb hne p hp hn
  exact criterion_of_weak (single_well volume h) ha hb hne hp hn

/-- The weak derivative, density, truncation, geometric estimates and
the entire selection and identification argument are composed here. -/
theorem main_from_FJM (h2 : 2 ≤ n)
    (h : FJM (EuclideanSpace.basisFun (Fin n) ℝ)) : Criterion n :=
  main_from_energy h2 (energy_of_fjm _ h)

end Elastic.Single
end
