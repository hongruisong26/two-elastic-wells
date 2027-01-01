import ElasticConnected
import ElasticDensityKernel

/-! Identification of the affine gradient from small smooth perturbations and a local strong limit. -/
noncomputable section
namespace Elastic.QC
open MeasureTheory Metric Set Filter
open scoped Topology ENNReal
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
local notation "B" => ball (0:E) 1

/-- The normalized mean of the perturbed gradient detects its affine part.
The product with the kernel has compact support even when the displacement does not. -/
private theorem test_formula {r : ℝ} (k : Density.Kernel E r)
    (A Q : E →L[ℝ] E) {u : E → E} (hu : ContDiff ℝ 1 u) (e : E) :
    (∫ x, k.φ x • ((A + fderiv ℝ u x - Q) e)) +
      (∫ x, fderiv ℝ k.φ x e • u x) = A e - Q e := by
  have hd : ContDiff ℝ 1 (k.φ • u) := (k.smooth.of_le (by simp)).smul hu
  have hs : HasCompactSupport (k.φ • u) := k.compact.smul_right
  obtain ⟨L,hL⟩ := ContDiff.lipschitzWith_of_hasCompactSupport hs hd (by simp)
  have hz := Sobolev.compact_derivative_integral hd.continuous hs hL.norm_sub_le
    (Eventually.of_forall (hd.differentiable one_ne_zero)) e
  have i₁ : Integrable (fun x => k.φ x • ((A + fderiv ℝ u x - Q) e)) := by
    apply Continuous.integrable_of_hasCompactSupport _ k.compact.smul_right
    exact k.smooth.continuous.smul (((continuous_const.add
      (hu.continuous_fderiv one_ne_zero)).sub continuous_const).clm_apply continuous_const)
  have i₂ : Integrable (fun x => fderiv ℝ k.φ x e • u x) :=
    (((k.smooth.continuous_fderiv (by simp)).clm_apply continuous_const).smul
      hu.continuous).integrable_of_hasCompactSupport (k.compact.fderiv_apply ℝ e).smul_right
  have i₃ : Integrable (fun x => fderiv ℝ (k.φ • u) x e) :=
    ((hd.continuous_fderiv one_ne_zero).clm_apply continuous_const).integrable_of_hasCompactSupport
      (hs.fderiv_apply ℝ e)
  calc
    _ = (∫ x, k.φ x • (A e - Q e)) + (∫ x, fderiv ℝ (k.φ • u) x e) := by
      rw [← integral_add i₁ i₂, ← integral_add (k.integ.smul_const _) i₃]
      apply integral_congr_ae
      refine Eventually.of_forall fun x => ?_
      dsimp only
      rw [fderiv_smul (k.smooth.differentiable (by simp) x) (hu.differentiable one_ne_zero x)]
      simp only [sub_apply, add_apply,
        smul_apply, ContinuousLinearMap.smulRight_apply, smul_sub, smul_add]
      abel
    _ = _ := by rw [integral_smul_const, k.mass, one_smul, hz, add_zero]

private theorem on_ball {Y : Type*} [NormedAddCommGroup Y] {g : E → Y}
    (hg : Continuous g) : IntegrableOn g B :=
  (hg.continuousOn.integrableOn_compact (isCompact_closedBall _ _)).mono_set
    ball_subset_closedBall

/-- Local strong convergence suffices to identify the gradient, without any trace assumption. -/
theorem identify {V : Set E} (ho : IsOpen V) (h₀ : (0:E) ∈ V) (sub : V ⊆ B)
    {A Q : E →L[ℝ] E} {u : ℕ → E → E} (hu : ∀ j, ContDiff ℝ 1 (u j))
    {ε : ℕ → ℝ} (he : Tendsto ε atTop (𝓝 0)) (hb : ∀ j x, ‖u j x‖ ≤ ε j)
    (hl : Tendsto (fun j => ∫ x in V, ‖A + fderiv ℝ (u j) x - Q‖) atTop (𝓝 0)) :
    A = Q := by
  obtain ⟨r,hr,subr⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (ho.mem_nhds h₀)
  let k := Density.Kernel.choose E hr
  obtain ⟨C,hC⟩ := (isCompact_closedBall (0:E) 1).exists_bound_of_continuousOn
    k.smooth.continuous.continuousOn
  apply ContinuousLinearMap.ext
  intro e
  have iD : Integrable (fun x => ‖fderiv ℝ k.φ x e‖) :=
    (((k.smooth.continuous_fderiv (by simp)).clm_apply continuous_const).integrable_of_hasCompactSupport
      (k.compact.fderiv_apply ℝ e)).norm
  have hlim := (hl.const_mul (C * ‖e‖)).add (he.const_mul (∫ x, ‖fderiv ℝ k.φ x e‖))
  rw [mul_zero,mul_zero,add_zero] at hlim
  apply sub_eq_zero.mp
  apply norm_le_zero_iff.mp
  apply ge_of_tendsto hlim
  refine Eventually.of_forall fun j => ?_
  rw [← test_formula k A Q (hu j) e]
  refine (norm_add_le _ _).trans (add_le_add ?_ ?_)
  · have hz (x : E) (hx : x ∉ V) : k.φ x • ((A + fderiv ℝ (u j) x - Q) e) = 0 := by
      have hφ : k.φ x = 0 := by
        by_contra hn
        exact hx (subr (ball_subset_closedBall (k.supp hn)))
      rw [hφ,zero_smul]
    have ig : IntegrableOn (fun x => ‖A + fderiv ℝ (u j) x - Q‖) V :=
      (on_ball ((continuous_const.add ((hu j).continuous_fderiv one_ne_zero)).sub
        continuous_const).norm).mono_set sub
    rw [← setIntegral_eq_integral_of_forall_compl_eq_zero hz, ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (Eventually.of_forall fun _ => norm_nonneg _) (ig.const_mul _) ?_)
    filter_upwards [ae_restrict_mem ho.measurableSet] with x hx
    rw [norm_smul]
    calc
      _ ≤ C * (‖A + fderiv ℝ (u j) x - Q‖ * ‖e‖) :=
        mul_le_mul (hC _ (ball_subset_closedBall (sub hx))) ((A + fderiv ℝ (u j) x - Q).le_opNorm e)
          (norm_nonneg _) ((norm_nonneg _).trans (hC _ (ball_subset_closedBall (sub hx))))
      _ = _ := by ring
  · rw [mul_comm _ (ε j), ← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans (integral_mono_of_nonneg
      (Eventually.of_forall fun _ => norm_nonneg _) (iD.const_mul _) ?_)
    refine Eventually.of_forall fun x => ?_
    dsimp only
    rw [norm_smul,mul_comm]
    exact mul_le_mul_of_nonneg_right (hb j x) (norm_nonneg _)

/-- The local strong limit belongs to the compact constraint set. -/
theorem limit_mem {W : Set (E →L[ℝ] E)} (hw : IsCompact W) (hne : W.Nonempty)
    {V : Set E} (ho : IsOpen V) (h₀ : (0:E) ∈ V) (sub : V ⊆ B)
    {H : ℕ → E → E →L[ℝ] E} (hc : ∀ j, Continuous (H j))
    (ht : Tendsto (fun j => ∫ x in B, infDist (H j x) W) atTop (𝓝 0))
    {Q : E →L[ℝ] E} (hl : Tendsto (fun j => ∫ x in V, ‖H j x - Q‖) atTop (𝓝 0)) :
    Q ∈ W := by
  have hf : volume V ≠ ∞ := measure_ne_top_of_subset sub measure_ball_lt_top.ne
  have hp : 0 < volume.real V := ENNReal.toReal_pos (ho.measure_pos volume ⟨_,h₀⟩).ne' hf
  have hm : volume.real V * infDist Q W ≤ 0 := by
    have hlim := ht.add hl
    rw [zero_add] at hlim
    apply ge_of_tendsto hlim
    refine Eventually.of_forall fun j => ?_
    have hi : IntegrableOn (fun x => infDist (H j x) W) B :=
      on_ball ((continuous_infDist_pt W).comp (hc j))
    have hi' : IntegrableOn (fun x => ‖H j x - Q‖) V :=
      (on_ball ((hc j).sub continuous_const).norm).mono_set sub
    have hiV := hi.mono_set sub
    calc
      _ = ∫ _ in V, infDist Q W := by rw [setIntegral_const, smul_eq_mul]
      _ ≤ ∫ x in V, infDist (H j x) W + ‖H j x - Q‖ := by
        refine setIntegral_mono_on (integrableOn_const hf) (hiV.add hi') ho.measurableSet ?_
        intro x _
        rw [← dist_eq_norm, dist_comm]
        exact infDist_le_infDist_add_dist
      _ ≤ _ := by
        rw [integral_add hiV hi']
        exact add_le_add (setIntegral_mono_set hi (Eventually.of_forall fun _ =>
          infDist_nonneg) (Eventually.of_forall fun _ hx => sub hx)) le_rfl
  obtain ⟨R,hR,hR'⟩ := hw.exists_infDist_eq_dist hne Q
  have hz : infDist Q W = 0 := le_antisymm (nonpos_of_mul_nonpos_right hm hp) infDist_nonneg
  rw [dist_eq_zero.mp (hR'.symm.trans hz)]
  exact hR

/-- If arbitrarily small C¹ perturbations make the mean distance to a compact well vanish,
local strong rigidity already forces the underlying affine gradient into the well. -/
theorem affine {W : Set (E →L[ℝ] E)} (hw : IsCompact W) (hne : W.Nonempty)
    (hp : Elastic.Forward.Patch W) (A : E →L[ℝ] E)
    (h : ∀ ε : ℝ, 0 < ε → ∃ u : E → E, ContDiff ℝ 1 u ∧ (∀ x : E, ‖u x‖ ≤ ε) ∧
      (∫ x in B, infDist (A + fderiv ℝ u x) W) ≤ ε) : A ∈ W := by
  let ε (j : ℕ) : ℝ := 1 / ((j : ℝ) + 1)
  have ep (j : ℕ) : 0 < ε j := by unfold ε; positivity
  have he : Tendsto ε atTop (𝓝 0) := tendsto_one_div_add_atTop_nhds_zero_nat
  choose u hu hb hd using fun j => h (ε j) (ep j)
  let f (j : ℕ) (x : E) := A x + u j x
  let H (j : ℕ) (x : E) := A + fderiv ℝ (u j) x
  have cf (j : ℕ) : Continuous (f j) := A.continuous.add (hu j).continuous
  have cH (j : ℕ) : Continuous (H j) := continuous_const.add ((hu j).continuous_fderiv one_ne_zero)
  have ha (j : ℕ) : Nonempty (Good.ApproxOn volume B (f j) (H j)) := by
    refine ⟨{ k := fun _ => f j, D := fun _ => H j, ck := fun _ => cf j, cD := fun _ => cH j
              hd := fun _ x _ => ?_, tk := by simp, tD := by simp }⟩
    exact A.hasFDerivAt.add ((hu j).differentiable one_ne_zero x).hasFDerivAt
  have ht : Tendsto (fun j => ∫ x in B, infDist (H j x) W) atTop (𝓝 0) :=
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds he
      (fun _ => integral_nonneg fun _ => infDist_nonneg) hd
  obtain ⟨V,ho,h₀,sub,s,Q,hs,hl⟩ := hp 0 1 one_pos f H
    (fun j => on_ball (cf j)) (fun j => on_ball (cH j)) ha ht
  have hq : Q ∈ W := limit_mem hw hne ho h₀ sub (fun j => cH (s j))
    (ht.comp hs.tendsto_atTop) hl
  have heq : A = Q := identify ho h₀ sub (u := u ∘ s) (fun j => hu (s j))
    (he.comp hs.tendsto_atTop) (fun j => hb (s j)) hl
  exact heq.symm ▸ hq

end Elastic.QC
end