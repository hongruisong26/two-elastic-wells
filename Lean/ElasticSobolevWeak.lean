import ElasticSobolevShift

/-! Weak gradient with compactly supported smooth scalar tests.
We use an E-valued Bochner identity for every constant test direction v.
Taking each scalar component gives the usual distributional identities. -/
noncomputable section
namespace Elastic.Sobolev
open MeasureTheory Measure Filter Set Metric
open scoped NNReal ENNReal Topology ContDiff
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

theorem test_product_bound {f : E → E} {φ : E → ℝ} {L K : ℝ≥0}
    (hf : LipschitzWith L f) (hφ : LipschitzWith K φ) (hs : HasCompactSupport φ) :
    ∃ C : ℝ, ∀ x y : E, ‖(φ • f) x - (φ • f) y‖ ≤ C * ‖x-y‖ := by
  obtain ⟨A,hA⟩ := hs.exists_bound_of_continuous hφ.continuous
  obtain ⟨B,hB⟩ := IsCompact.exists_bound_of_continuousOn (s := tsupport φ) hs
    hf.continuous.continuousOn
  let C := |A| * (L:ℝ) + (K:ℝ) * |B|
  have hc : 0 ≤ C := by unfold C; positivity
  have hbound (x y : E) (hy : φ y ≠ 0) : ‖(φ • f) x - (φ • f) y‖ ≤ C * ‖x-y‖ := by
    have hxy : ‖(φ • f) x - (φ • f) y‖ ≤
        ‖φ x • f x - φ x • f y‖ + ‖φ x • f y - φ y • f y‖ := by
      change ‖φ x • f x - φ y • f y‖ ≤ _
      simpa only [dist_eq_norm] using
        dist_triangle (φ x • f x) (φ x • f y) (φ y • f y)
    rw [← smul_sub, ← sub_smul,norm_smul,norm_smul] at hxy
    have ha : ‖φ x‖ ≤ |A| := (hA x).trans (le_abs_self _)
    have hb : ‖f y‖ ≤ |B| := (hB y (subset_tsupport _ hy)).trans (le_abs_self _)
    calc
      _ ≤ _ := hxy
      _ ≤ |A| * ((L:ℝ) * ‖x-y‖) + ((K:ℝ) * ‖x-y‖) * |B| :=
        add_le_add (mul_le_mul ha (hf.norm_sub_le x y) (norm_nonneg _) (abs_nonneg _))
          (mul_le_mul (hφ.norm_sub_le x y) hb (norm_nonneg _) (by positivity))
      _ = _ := by unfold C; ring
  refine ⟨C,?_⟩
  intro x y
  by_cases hy : φ y = 0
  · by_cases hx : φ x = 0
    · change ‖φ x • f x - φ y • f y‖ ≤ _
      rw [hx,hy,zero_smul,zero_smul,sub_zero,norm_zero]
      exact mul_nonneg hc (norm_nonneg _)
    · rw [norm_sub_rev, norm_sub_rev x y]
      exact hbound y x hx
  · exact hbound x y hy

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]

def HasWeakGradient (D : Set E) (f : E → E) (F : E → E →L[ℝ] E) : Prop :=
  ∀ (v : E) (φ : E → ℝ), ContDiff ℝ ∞ φ → HasCompactSupport φ → tsupport φ ⊆ D →
    IntegrableOn (fun x => φ x • F x v) D ∧
    IntegrableOn (fun x => (fderiv ℝ φ x v) • f x) D ∧
    (∫ x in D, φ x • F x v) = -(∫ x in D, (fderiv ℝ φ x v) • f x)

def SobolevOn (p : ℝ≥0∞) (D : Set E) (f : E → E) (F : E → E →L[ℝ] E) : Prop :=
  MemLp f p (volume.restrict D) ∧ MemLp F p (volume.restrict D) ∧ HasWeakGradient D f F

theorem directional_derivative_memLp_top {f : E → E} {L : ℝ≥0}
    (hf : LipschitzWith L f) (v : E) :
    MemLp (fun x => fderiv ℝ f x v) ∞ volume := by
  apply memLp_top_of_bound (measurable_fderiv_apply_const ℝ f v).aestronglyMeasurable
    ((L:ℝ) * ‖v‖)
  apply Eventually.of_forall
  intro x
  exact ((fderiv ℝ f x).le_opNorm v).trans
    (mul_le_mul_of_nonneg_right (norm_fderiv_le_of_lipschitz ℝ hf) (norm_nonneg _))

theorem lipschitz_weak_gradient {f : E → E} {L : ℝ≥0} (hf : LipschitzWith L f)
    (hd : ∀ᵐ x : E, DifferentiableAt ℝ f x) (D : Set E) :
    HasWeakGradient D f (fderiv ℝ f) := by
  intro v φ hφ hs hsD
  have hA : Integrable (fun x => φ x • fderiv ℝ f x v) :=
    (hφ.continuous.integrable_of_hasCompactSupport hs).smul_of_top_left
      (directional_derivative_memLp_top hf v)
  have hB : Integrable (fun x => (fderiv ℝ φ x v) • f x) := by
    apply Continuous.integrable_of_hasCompactSupport
    · exact ((hφ.continuous_fderiv (by simp)).clm_apply continuous_const).smul hf.continuous
    · exact (hs.fderiv_apply ℝ v).smul_right
  refine ⟨hA.integrableOn,hB.integrableOn,?_⟩
  have hA0 (x : E) (hx : x ∉ D) : φ x • fderiv ℝ f x v = 0 := by
    have hz : φ x = 0 := by
      by_contra hn
      exact hx (hsD (subset_tsupport φ hn))
    rw [hz,zero_smul]
  have hB0 (x : E) (hx : x ∉ D) : (fderiv ℝ φ x v) • f x = 0 := by
    have hz : fderiv ℝ φ x v = 0 := by
      by_contra hn
      exact hx (hsD (tsupport_fderiv_apply_subset ℝ v (subset_tsupport _ hn)))
    rw [hz,zero_smul]
  rw [setIntegral_eq_integral_of_forall_compl_eq_zero hA0,
    setIntegral_eq_integral_of_forall_compl_eq_zero hB0,← add_eq_zero_iff_eq_neg,
    ← integral_add hA hB]
  obtain ⟨K,hK⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs hφ (by simp)
  obtain ⟨C,hC⟩ := test_product_bound hf hK hs
  have hdiff (x : E) : DifferentiableAt ℝ φ x := hφ.differentiable (by simp) x
  have hdiff' : ∀ᵐ x : E, DifferentiableAt ℝ (φ • f) x := by
    filter_upwards [hd] with x hx
    exact (hdiff x).smul hx
  have hz := compact_derivative_integral (hφ.continuous.smul hf.continuous)
    hs.smul_right hC hdiff' v
  refine Eq.trans (integral_congr_ae ?_) hz
  filter_upwards [hd] with x hx
  rw [fderiv_smul (hdiff x) hx]
  rfl

end Elastic.Sobolev
