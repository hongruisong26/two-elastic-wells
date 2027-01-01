import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Analysis.Matrix.Normed
import Mathlib.Analysis.InnerProductSpace.Adjoint
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Positivity

open scoped RealInnerProductSpace
noncomputable section
namespace Elastic.MetricLink

variable {ι E : Type*} [Fintype ι] [NormedAddCommGroup E] [InnerProductSpace ℝ E]

/-!
The continuous operator space retains its original operator norm.  Its
orthonormal columns are placed in an ℓ² product of copies of E, where the
distance is exactly the Frobenius distance.  No change of global instances.
-/

private def columns (b : OrthonormalBasis ι ℝ E) :
    (E →L[ℝ] E) →ₗ[ℝ] PiLp 2 (fun _ : ι => E) where
  toFun F := WithLp.toLp 2 (fun i => F (b i))
  map_add' _ _ := PiLp.ext fun _ => rfl
  map_smul' _ _ := PiLp.ext fun _ => rfl

private theorem norm_columns_sq (b : OrthonormalBasis ι ℝ E) (F : E →L[ℝ] E) :
    ‖columns b F‖ ^ 2 = ∑ i, ‖F (b i)‖ ^ 2 :=
  PiLp.norm_sq_eq_of_L2 _ _

private theorem columns_bound (b : OrthonormalBasis ι ℝ E) (F : E →L[ℝ] E) :
    ‖columns b F‖ ≤ Real.sqrt (Fintype.card ι) * ‖F‖ := by
  apply (sq_le_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [norm_columns_sq, mul_pow, Real.sq_sqrt (by positivity)]
  calc
    _ ≤ ∑ _i : ι, ‖F‖ ^ 2 := by
      refine Finset.sum_le_sum fun i _ => pow_le_pow_left₀ (norm_nonneg _) ?_ 2
      simpa only [b.orthonormal.1 i, mul_one] using F.le_opNorm (b i)
    _ = _ := by simp

/-- Column representation as a continuous real-linear operator. -/
def encode (b : OrthonormalBasis ι ℝ E) :
    (E →L[ℝ] E) →L[ℝ] PiLp 2 (fun _ : ι => E) :=
  (columns b).mkContinuous (Real.sqrt (Fintype.card ι)) (columns_bound b)

@[simp] theorem encode_apply (b : OrthonormalBasis ι ℝ E) (F : E →L[ℝ] E) (i : ι) :
    encode b F i = F (b i) := rfl

theorem norm_sq (b : OrthonormalBasis ι ℝ E) (F : E →L[ℝ] E) :
    ‖encode b F‖ ^ 2 = ∑ i, ‖F (b i)‖ ^ 2 :=
  norm_columns_sq b F

/-- Upper comparison with the square root of the dimension. -/
theorem upper (b : OrthonormalBasis ι ℝ E) (F : E →L[ℝ] E) :
    ‖encode b F‖ ≤ Real.sqrt (Fintype.card ι) * ‖F‖ :=
  columns_bound b F

/-- The operator norm is controlled by the Frobenius norm, with constant one. -/
theorem dominates (b : OrthonormalBasis ι ℝ E) (F : E →L[ℝ] E) :
    ‖F‖ ≤ ‖encode b F‖ := by
  apply F.opNorm_le_bound (norm_nonneg _)
  intro x
  calc
    ‖F x‖ = ‖∑ i, ⟪b i, x⟫ • F (b i)‖ := by
      conv_lhs => rw [← b.sum_repr' x, map_sum]
      simp only [map_smul]
    _ ≤ ∑ i, ‖⟪b i, x⟫ • F (b i)‖ := norm_sum_le _ _
    _ = ∑ i, ‖⟪b i, x⟫‖ * ‖F (b i)‖ := by simp only [norm_smul]
    _ ≤ Real.sqrt (∑ i, ‖⟪b i, x⟫‖ ^ 2) * Real.sqrt (∑ i, ‖F (b i)‖ ^ 2) :=
      Real.sum_mul_le_sqrt_mul_sqrt _ _ _
    _ = _ := by
      rw [b.sum_sq_norm_inner_right, ← norm_sq, Real.sqrt_sq (norm_nonneg _),
        Real.sqrt_sq (norm_nonneg _), mul_comm]

theorem distance_sq (b : OrthonormalBasis ι ℝ E) (F G : E →L[ℝ] E) :
    dist (encode b F) (encode b G) ^ 2 = ∑ i, ‖F (b i) - G (b i)‖ ^ 2 := by
  rw [dist_eq_norm, ← map_sub, norm_sq]
  rfl

theorem dist_dominates (b : OrthonormalBasis ι ℝ E) (F G : E →L[ℝ] E) :
    dist F G ≤ dist (encode b F) (encode b G) := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact dominates b (F-G)

theorem dist_upper (b : OrthonormalBasis ι ℝ E) (F G : E →L[ℝ] E) :
    dist (encode b F) (encode b G) ≤ Real.sqrt (Fintype.card ι) * dist F G := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub]
  exact upper b (F-G)

theorem injective (b : OrthonormalBasis ι ℝ E) : Function.Injective (encode b) := by
  intro F G h
  apply dist_eq_zero.mp
  refine le_antisymm ?_ dist_nonneg
  simpa only [h, dist_self] using dist_dominates b F G

variable {κ : Type*} [Fintype κ]

/-- Sum of the squares of all matrix entries, allowing distinct orthonormal
    bases for the inputs and outputs. -/
theorem entries_sq (b : OrthonormalBasis ι ℝ E) (c : OrthonormalBasis κ ℝ E)
    (F : E →L[ℝ] E) :
    ‖encode b F‖ ^ 2 = ∑ i, ∑ j, ⟪c i, F (b j)⟫ ^ 2 := by
  rw [Finset.sum_comm, norm_sq]
  simp only [c.sum_sq_inner_right]

/-- Independence of the input basis, by taking the adjoint in each row
    and applying Parseval. The two index types need not be definitionally equal. -/
theorem norm_basis_independent (b : OrthonormalBasis ι ℝ E) (c : OrthonormalBasis κ ℝ E)
    (F : E →L[ℝ] E) : ‖encode b F‖ = ‖encode c F‖ := by
  have : FiniteDimensional ℝ E := b.toBasis.finiteDimensional_of_finite
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [entries_sq b c, entries_sq c c]
  simp only [← ContinuousLinearMap.adjoint_inner_left, b.sum_sq_inner_left, c.sum_sq_inner_left]

theorem distance_basis_independent (b : OrthonormalBasis ι ℝ E)
    (c : OrthonormalBasis κ ℝ E) (F G : E →L[ℝ] E) :
    dist (encode b F) (encode b G) = dist (encode c F) (encode c G) := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub, norm_basis_independent b c]

/-- Evaluation on adjoints gives the row form of the same Frobenius norm. -/
theorem norm_adjoint [CompleteSpace E] (b : OrthonormalBasis ι ℝ E) (F : E →L[ℝ] E) :
    ‖encode b (ContinuousLinearMap.adjoint F)‖ = ‖encode b F‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq, entries_sq b b F]
  simp only [← ContinuousLinearMap.adjoint_inner_left, b.sum_sq_inner_left]

/-- Left composition by a norm-preserving map preserves the encoded norm. -/
theorem norm_comp_left (b : OrthonormalBasis ι ℝ E) (Q F : E →L[ℝ] E)
    (hQ : ∀ x, ‖Q x‖ = ‖x‖) :
    ‖encode b (Q.comp F)‖ = ‖encode b F‖ := by
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq, norm_sq]
  simp only [ContinuousLinearMap.comp_apply, hQ]

/-- Right composition amounts to an orthonormal change of the input basis. -/
theorem norm_comp_right (b : OrthonormalBasis ι ℝ E) (Q F : E →L[ℝ] E)
    (hQ : ∀ x, ‖Q x‖ = ‖x‖) :
    ‖encode b (F.comp Q)‖ = ‖encode b F‖ := by
  have : FiniteDimensional ℝ E := b.toBasis.finiteDimensional_of_finite
  let U : E →ₗᵢ[ℝ] E := ⟨Q.toLinearMap,hQ⟩
  let V := U.toLinearIsometryEquiv rfl
  refine Eq.trans ?_ (norm_basis_independent (b.map V) b F)
  apply (sq_eq_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  rw [norm_sq, norm_sq]
  rfl

/-- Distance in the encoded space is invariant under a common left rotation. -/
theorem distance_comp_left (b : OrthonormalBasis ι ℝ E) (Q F G : E →L[ℝ] E)
    (hQ : ∀ x, ‖Q x‖ = ‖x‖) :
    dist (encode b (Q.comp F)) (encode b (Q.comp G)) = dist (encode b F) (encode b G) := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub, ← ContinuousLinearMap.comp_sub]
  exact norm_comp_left b Q _ hQ

theorem distance_comp_right (b : OrthonormalBasis ι ℝ E) (Q F G : E →L[ℝ] E)
    (hQ : ∀ x, ‖Q x‖ = ‖x‖) :
    dist (encode b (F.comp Q)) (encode b (G.comp Q)) = dist (encode b F) (encode b G) := by
  rw [dist_eq_norm, dist_eq_norm, ← map_sub, ← map_sub, ← ContinuousLinearMap.sub_comp]
  exact norm_comp_right b Q _ hQ

section Matrix
open scoped Matrix.Norms.Frobenius
variable [DecidableEq ι]

/-- Identification with mathlib's matrix Frobenius norm in orthonormal coordinates. -/
theorem frobenius_norm (b : OrthonormalBasis ι ℝ E) (c : OrthonormalBasis κ ℝ E)
    (F : E →L[ℝ] E) :
    ‖encode b F‖ = ‖LinearMap.toMatrix b.toBasis c.toBasis F.toLinearMap‖ := by
  rw [Matrix.frobenius_norm_def, ← Real.sqrt_eq_rpow]
  simp only [LinearMap.toMatrix_apply, c.coe_toBasis_repr_apply, c.repr_apply_apply,
    b.coe_toBasis, ContinuousLinearMap.coe_coe, Real.rpow_two, Real.norm_eq_abs, sq_abs]
  rw [← entries_sq b c, Real.sqrt_sq (norm_nonneg _)]

/-- Exact matrix Frobenius distance. ‖F-G‖ in the source still means operator norm. -/
theorem frobenius_distance (b : OrthonormalBasis ι ℝ E) (c : OrthonormalBasis κ ℝ E)
    (F G : E →L[ℝ] E) :
    dist (encode b F) (encode b G) =
      ‖LinearMap.toMatrix b.toBasis c.toBasis F.toLinearMap -
        LinearMap.toMatrix b.toBasis c.toBasis G.toLinearMap‖ := by
  rw [dist_eq_norm, ← map_sub, ← map_sub]
  exact frobenius_norm b c (F - G)

end Matrix
end Elastic.MetricLink
