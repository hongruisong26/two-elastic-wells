import ElasticDirectWeight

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

def PiolaTest : Prop :=
  ∀ {L K : ℝ≥0} {v g : E → E}, LipschitzWith L v → LipschitzWith K g →
    (∀ x, x ∉ B → g x = 0) →
    (∫ x in B, ∑ i, ⟪cof b (fderiv ℝ v x) (b i), fderiv ℝ g x (b i)⟫ ∂μ) = 0

omit [DecidableEq ι] [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
private theorem pair_bound (F G : E →L[ℝ] E) :
    ‖∑ i, ⟪F (b i), G (b i)⟫‖ ≤ Fintype.card ι * (‖F‖ * ‖G‖) := by
  apply (norm_sum_le ..).trans
  calc
    _ ≤ ∑ _i : ι, ‖F‖ * ‖G‖ := by
      refine Finset.sum_le_sum fun i _ => (norm_inner_le_norm ..).trans ?_
      simpa only [b.orthonormal.1 i,mul_one] using
        mul_le_mul (F.le_opNorm (b i)) (G.le_opNorm (b i)) (norm_nonneg _) (by positivity)
    _ = _ := by simp

omit [DecidableEq ι] [Measure.IsAddHaarMeasure μ] in
private theorem by_bound {f g : E → E →L[ℝ] E} (hf : Measurable f) (hg : Measurable g)
    {c : E → ℝ} (hi : IntegrableOn c B μ)
    (he : ∀ x, Fintype.card ι * (‖f x‖ * ‖g x‖) ≤ c x) :
    IntegrableOn (fun x => ∑ i, ⟪f x (b i),g x (b i)⟫) B μ := by
  apply hi.mono' _ (Eventually.of_forall fun x => (pair_bound b _ _).trans (he x))
  exact (show Measurable (fun x => ∑ i, ⟪f x (b i), g x (b i)⟫) by fun_prop).aestronglyMeasurable

theorem tested {D : ℝ} (hd : 0 < D)
    (hD : ∀ F : E →L[ℝ] E, ‖F‖ ≤ (L:ℝ) → ‖F - cof b F‖ ≤ D * infDist F (SO E))
    (hp : PiolaTest b μ) (hv : LipschitzWith L v) {M : ℝ≥0} (hw : LipschitzWith K w)
    (h0 : ‖w 0‖ ≤ (M:ℝ)) :
    |∫ x in B, ((1-‖x‖^2) * (∑ i, ⟪fderiv ℝ v x (b i), fderiv ℝ w x (b i)⟫) -
      2 * ⟪fderiv ℝ v x x, w x⟫) ∂μ| ≤
      (Fintype.card ι * D * (2*((M:ℝ)+K)+K)) * dE v := by
  let _ : IsFiniteMeasure (μ.restrict B) := ⟨by rw [Measure.restrict_apply_univ]; exact measure_ball_lt_top⟩
  let g := fun x => weight 1 x • w x
  let F := fderiv ℝ v
  let T := fderiv ℝ g
  let P := fun x => cof b (F x)
  let R := fun x => F x - P x
  let A := 2*((M:ℝ)+K)+K
  let N := (Fintype.card ι : ℝ)
  let H := fun (Y : E → E →L[ℝ] E) (x:E) => ∑ i, ⟪Y x (b i), T x (b i)⟫
  have hg := cutoff hw h0
  have hP : (∫ x in B, H P x ∂μ) = 0 := by
    apply hp hv hg
    intro x hx
    simp only [mem_ball,dist_zero_right,not_lt] at hx
    rw [weight_out 1 hx,zero_smul]
  have ht (x:E) : ‖T x‖ ≤ A := by
    simpa using (show ‖T x‖ ≤ ((2*(M+K)+K:ℝ≥0):ℝ) from norm_fderiv_le_of_lipschitz ℝ hg)
  have hf (x:E) : ‖F x‖ ≤ L := norm_fderiv_le_of_lipschitz ℝ hv
  let c := fun x => N*D*A * infDist (F x) (SO E)
  have hc : IntegrableOn c B μ :=
    (Elastic.Bridge.distance_integrable (derivative_integrable hv) Elastic.Sign.SO_nonempty).const_mul _
  have he (x:E) : N * (‖R x‖ * ‖T x‖) ≤ c x := by
    apply (mul_le_mul_of_nonneg_left
      (mul_le_mul (hD _ (hf x)) (ht x) (norm_nonneg _) (by exact mul_nonneg hd.le infDist_nonneg))
      (show 0 ≤ N by unfold N; positivity)).trans
    unfold c
    exact le_of_eq (by ring)

  have mF : Measurable F := measurable_fderiv ℝ v
  have mT : Measurable T := measurable_fderiv ℝ g
  have mP : Measurable P := (smooth_cof b).continuous.measurable.comp mF
  have iR : IntegrableOn (H R) B μ := by_bound b μ (mF.sub mP) mT hc he
  have iF : IntegrableOn (H F) B μ := by
    apply by_bound b μ mF mT (c := fun _ => N * ((L:ℝ)*A))
      (integrableOn_const measure_ball_lt_top.ne)
    exact fun x => mul_le_mul_of_nonneg_left
      (mul_le_mul (hf x) (ht x) (norm_nonneg _) L.coe_nonneg) (Nat.cast_nonneg _)
  have hsub : (fun x => H F x - H R x) = H P := by
    funext x
    simp only [H,R,_root_.sub_apply,inner_sub_left,Finset.sum_sub_distrib,
      sub_sub_cancel]
  rw [← hsub,integral_sub iF iR,sub_eq_zero] at hP
  have htst : (∫ x in B, H F x ∂μ) =
      ∫ x in B, ((1-‖x‖^2) * (∑ i, ⟪F x (b i), fderiv ℝ w x (b i)⟫) -
        2 * ⟪F x x, w x⟫) ∂μ := by
    apply integral_congr_ae
    filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae
      (hw.ae_differentiableAt (μ := μ))] with x hx dx
    exact trace_formula b hx dx _
  rw [← htst,hP,← Real.norm_eq_abs]
  apply (norm_integral_le_integral_norm ..).trans
  have hh := integral_mono iR.norm hc (fun x => (pair_bound b (R x) (T x)).trans (he x))
  unfold c at hh
  rw [integral_const_mul] at hh
  exact hh

end Elastic.Direct
end
