import ElasticPiolaParts
import ElasticPiolaDiv

/-! The weak Piola identity for smooth maps and Lipschitz tests on the ball. -/
noncomputable section
namespace Elastic.Piola
open MeasureTheory Metric Filter Equiv
open scoped RealInnerProductSpace ContDiff NNReal Topology
variable {ι E : Type*} [Fintype ι] [DecidableEq ι]
  [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  (b : OrthonormalBasis ι ℝ E) {v g : E → E} {K : ℝ≥0}
local notation "B" => ball (0:E) 1

theorem row_integral (hv : ContDiff ℝ ∞ v) (hg : LipschitzWith K g)
    (h0 : ∀ x, x ∉ B → g x = 0) (r : ι) :
    IntegrableOn (fun x => ∑ σ : Perm ι, parity σ *
      (minorProd b v r σ x * ⟪b r, fderiv ℝ g x (b (σ r))⟫)) B ∧
    (∫ x in B, ∑ σ : Perm ι, parity σ *
      (minorProd b v r σ x * ⟪b r, fderiv ℝ g x (b (σ r))⟫)) = 0 := by
  let P := minorProd b v r
  let A (σ : Perm ι) (x : E) := parity σ * (P σ x * ⟪b r, fderiv ℝ g x (b (σ r))⟫)
  let D (σ : Perm ι) (x : E) := parity σ * (fderiv ℝ (P σ) x (b (σ r)) * ⟪b r, g x⟫)
  have h (σ : Perm ι) := scalar_parts hg h0 (minor_smooth b hv r σ) (b (σ r)) (b r)
  have ha (σ : Perm ι) : IntegrableOn (A σ) B := Integrable.const_mul (h σ).1 _
  have hd (σ : Perm ι) : IntegrableOn (D σ) B := Integrable.const_mul (h σ).2.1 _
  have hh (σ : Perm ι) : (∫ x in B, A σ x) = -(∫ x in B, D σ x) := by
    unfold A D P
    rw [integral_const_mul, integral_const_mul, (h σ).2.2, mul_neg]
  have hz (x : E) : (∑ σ, D σ x) = 0 := by
    unfold D P
    simp_rw [← mul_assoc, ← Finset.sum_mul, divergence_zero b hv, zero_mul]
  refine ⟨integrable_finsetSum _ (fun σ _ => ha σ), ?_⟩
  change (∫ x in B, ∑ σ, A σ x) = 0
  rw [integral_finsetSum _ (fun σ _ => ha σ)]
  simp_rw [hh, Finset.sum_neg_distrib]
  rw [← integral_finsetSum _ (fun σ _ => hd σ)]
  simp only [hz, integral_zero, neg_zero]

theorem piola_smooth (hv : ContDiff ℝ ∞ v) (hg : LipschitzWith K g)
    (h0 : ∀ x, x ∉ B → g x = 0) :
    (∫ x in B, ∑ i, ⟪cof b (fderiv ℝ v x) (b i), fderiv ℝ g x (b i)⟫) = 0 := by
  simp_rw [pairing b]
  change (∫ x in B, ∑ r, ∑ σ : Perm ι, parity σ *
    (minorProd b v r σ x * ⟪b r, fderiv ℝ g x (b (σ r))⟫)) = 0
  rw [integral_finsetSum _ (fun r _ => (row_integral b hv hg h0 r).1)]
  exact Finset.sum_eq_zero (fun r _ => (row_integral b hv hg h0 r).2)

end Elastic.Piola
