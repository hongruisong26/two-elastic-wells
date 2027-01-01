import ElasticSimilarity
import Mathlib.Analysis.Calculus.ContDiff.Operations
import Mathlib.Analysis.Calculus.FDeriv.Mul
import Mathlib.Analysis.Calculus.FDeriv.Add
import Mathlib.Tactic.Positivity

/-! A fixed test can be inserted in any sufficiently small ball with the
same mean cost, while its uniform norm tends to zero with the radius. -/
noncomputable section
namespace Elastic.QC
open MeasureTheory Metric Set
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
local notation "B" => ball (0:E) 1
local notation "m" => volume.real (B)

theorem insert_cell (W : Set (E →L[ℝ] E)) (A : E →L[ℝ] E) (x : E)
    {u : E → E} (hu : ContDiff ℝ 1 u) (hs : tsupport u ⊆ B) {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0 < t → t ≤ r → ∃ g : E → E,
      ContDiff ℝ 1 g ∧ tsupport g ⊆ ball x t ∧ (∀ y, ‖g y‖ ≤ ε) ∧
      (∫ y in ball x t, infDist (A + fderiv ℝ g y) W) =
        volume.real (ball x t) * ((∫ y in B, infDist (A + fderiv ℝ u y) W) / m) := by
  have hc : HasCompactSupport u :=
    (isCompact_closedBall (0:E) 1).of_isClosed_subset (isClosed_tsupport _)
      (hs.trans ball_subset_closedBall)
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hu.continuous
  have hp : 0 < |C| + 1 := by positivity
  refine ⟨ε / (|C| + 1), div_pos he hp, ?_⟩
  intro t ht htr
  let T (y : E) := t⁻¹ • (y - x)
  let g (y : E) := t • u (T y)
  have hT : ContDiff ℝ 1 T := by unfold T; fun_prop
  refine ⟨g, contDiff_const.smul (hu.comp hT), ?_, ?_, ?_⟩
  · intro y hy
    have hy' : y ∈ tsupport (u ∘ T) := tsupport_smul_subset_right (fun _ => t) (u ∘ T) hy
    have hz : T y ∈ B := hs (tsupport_comp_subset_preimage u hT.continuous hy')
    unfold T at hz
    rw [mem_ball, dist_zero_right, norm_smul, Real.norm_of_nonneg (inv_pos.mpr ht).le,
      inv_mul_lt_iff₀ ht, mul_one] at hz
    rw [mem_ball, dist_eq_norm]
    exact hz
  · intro y
    unfold g
    rw [norm_smul, Real.norm_of_nonneg ht.le]
    have hb : ‖u (T y)‖ ≤ |C| + 1 :=
      (hC _).trans ((le_abs_self _).trans (le_add_of_nonneg_right zero_le_one))
    exact (mul_le_mul_of_nonneg_left hb ht.le).trans ((le_div_iff₀ hp).mp htr)
  · have hd (y : E) : fderiv ℝ g (x + t • y) = fderiv ℝ u y := by
      let z := x + t • y
      have htz : T z = y := by
        unfold T z
        rw [add_sub_cancel_left, inv_smul_smul₀ ht.ne']
      have hder : HasFDerivAt T (t⁻¹ • ContinuousLinearMap.id ℝ E) z :=
        ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const x).const_smul _
      have hd' := (((hu.differentiable one_ne_zero (T z)).hasFDerivAt.comp z hder).const_smul t)
      rw [htz] at hd'
      have hl (D : E →L[ℝ] E) : t • D.comp (t⁻¹ • ContinuousLinearMap.id ℝ E) = D := by
        ext a
        simp only [smul_apply, ContinuousLinearMap.comp_apply, ContinuousLinearMap.id_apply,
          map_smul, smul_inv_smul₀ ht.ne']
      rw [hl] at hd'
      exact hd'.fderiv
    have ha := Elastic.Similarity.scale_average volume x ht
      (fun y => infDist (A + fderiv ℝ g y) W)
    have hv : 0 < volume.real (ball x t) :=
      ENNReal.toReal_pos (measure_ball_pos _ _ ht).ne' measure_ball_lt_top.ne
    simp only [hd, setAverage_eq, smul_eq_mul] at ha
    rw [div_eq_inv_mul, ha, mul_inv_cancel_left₀ hv.ne']

end Elastic.QC
