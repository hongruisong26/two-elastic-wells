import ElasticLayerMass

open MeasureTheory Metric Filter Topology Set
open scoped ENNReal NNReal
noncomputable section
namespace Elastic.Endpoint
variable {n : ℕ}
local notation "X" => Fin (n+2) → ℝ
variable {ψ : ℝ → ℝ}

theorem cost (h : ContDiff ℝ 1 ψ) (hl : ψ (-1) = 0) (hr : ψ 1 = 1) :
    1 ≤ ∫ t in Ioo (-1:ℝ) 1, |deriv ψ t| := by
  have hd := h.differentiable one_ne_zero
  have he := intervalIntegral.integral_eq_sub_of_hasDerivAt
    (a := (-1:ℝ)) (b := 1) (fun x _ => (hd x).hasDerivAt)
    ((h.continuous_deriv le_rfl).intervalIntegrable _ _)
  rw [setIntegral_congr_set Ioo_ae_eq_Ioc,← intervalIntegral.integral_of_le (by norm_num)]
  have hm := intervalIntegral.abs_integral_le_integral_abs (μ := volume) (f := deriv ψ)
    (by norm_num : (-1:ℝ) ≤ 1)
  rwa [he,hl,hr,sub_zero,abs_one] at hm

theorem entry_bound (A : (Fin (n+2) → ℝ) →L[ℝ] (Fin (n+2) → ℝ)) :
    |A (basis0 n) 1| ≤ ‖A‖ := by
  have he : ‖basis0 n‖ ≤ 1 := by
    apply (pi_norm_le_iff_of_nonneg zero_le_one).mpr
    intro i
    by_cases hi : i = 0 <;> simp [basis0,hi]
  exact (norm_le_pi_norm (A (basis0 n)) 1).trans ((A.le_opNorm _).trans
    (mul_le_of_le_one_right (norm_nonneg A) he))

theorem layer_meas_tendsto (n : ℕ) :
    Tendsto (fun j : ℕ => volume (strip n ((j:ℝ)+1)⁻¹)) atTop (𝓝 0) := by
  have h : Tendsto (fun j : ℕ => ((j:ℝ)+1)⁻¹) atTop (𝓝 0) :=
    tendsto_inv_atTop_zero.comp (tendsto_atTop_mono (fun j : ℕ => le_add_of_nonneg_right (a := (j:ℝ)) zero_le_one) tendsto_natCast_atTop_atTop)
  have ht := ((h.const_mul 2).mul_const 2).mul_const ((2:ℝ)^n)
  simp only [mul_zero,zero_mul] at ht
  have he := (ENNReal.continuous_ofReal.tendsto 0).comp ht
  rw [ENNReal.ofReal_zero] at he
  apply he.congr
  intro j
  have hf : volume (strip n ((j:ℝ)+1)⁻¹) ≠ ∞ := by
    have hp : 0 < volume.real (strip n ((j:ℝ)+1)⁻¹) := by
      rw [strip_size n (by positivity : 0 < ((j:ℝ)+1)⁻¹)]
      positivity
    exact (ENNReal.toReal_pos_iff.mp hp).2.ne
  simp only [Function.comp_apply,← strip_size n (by positivity : 0 < ((j:ℝ)+1)⁻¹),
    measureReal_def,ENNReal.ofReal_toReal hf]

theorem strip_sub (n j : ℕ) : strip n ((j:ℝ)+1)⁻¹ ⊆ strip n 1 := by
  intro x hx
  obtain ⟨h,h'⟩ := strip_mem.mp hx
  exact strip_mem.mpr ⟨h.trans_le (inv_le_one_of_one_le₀ (by simp)),h'⟩

/-- The concentrated entry precludes uniform integrability of the matrix field. -/
theorem not_uniform (n : ℕ) (h : ContDiff ℝ 1 ψ) (hl : ψ (-1) = 0) (hr : ψ 1 = 1) :
    ¬ UniformIntegrable
      (fun j : ℕ => fderiv ℝ (layer ψ ((j:ℝ)+1) : (Fin (n+2) → ℝ) → (Fin (n+2) → ℝ)))
      1 (volume.restrict (strip n 1)) := by
  intro hu
  let T := (2:ℝ)^n / 2
  have hp : 0 < T := by unfold T; positivity
  obtain ⟨δ,hd,hδ⟩ := unifIntegrable_iff.mp hu.1 (ENNReal.ofReal (T/2))
    (ENNReal.ofReal_pos.mpr (half_pos hp))
  obtain ⟨j,hj⟩ := (ENNReal.tendsto_nhds_zero.mp (layer_meas_tendsto n) δ hd).exists
  let S := strip n ((j:ℝ)+1)⁻¹
  let G := fderiv ℝ (layer ψ ((j:ℝ)+1) : (Fin (n+2) → ℝ) → (Fin (n+2) → ℝ))
  have hi : IntegrableOn G S :=
    (show IntegrableOn G (strip n 1) volume from memLp_one_iff_integrable.mp (hu.memLp j)).mono_set
      (strip_sub n j)
  have hlp : eLpNorm G 1 (volume.restrict S) ≤ ENNReal.ofReal (T/2) := by
    have h₁ := hδ j S ((Measure.restrict_le_self (s := strip n 1) S).trans hj)
    rwa [Measure.restrict_restrict (strip_meas _ _),inter_eq_left.mpr (strip_sub n j)] at h₁
  have bound : (∫ x in S, ‖G x‖) ≤ T/2 := by
    apply (ENNReal.ofReal_le_ofReal_iff (half_pos hp).le).mp
    rwa [ofReal_integral_norm_eq_lintegral_eNorm hi,
      ← eLpNorm_one_eq_lintegral_eNorm hi.aestronglyMeasurable]
  have hm : IntegrableOn (fun x => |G x (basis0 n) 1|) S := by
    refine hi.norm.mono' ?_ (Eventually.of_forall fun x => ?_)
    · have hy : Measurable (fun x => G x (basis0 n)) :=
        measurable_fderiv_apply_const ℝ _ (basis0 n)
      have hz : Measurable (fun x => G x (basis0 n) 1) :=
        (measurable_pi_apply 1).comp hy
      exact (continuous_abs.measurable.comp hz).aestronglyMeasurable
    · rw [Real.norm_eq_abs,abs_abs]
      exact entry_bound (G x)
  have hle := (integral_mono hm hi.norm (fun x => entry_bound (G x))).trans bound
  unfold G S at hle
  rw [mass n (h.differentiable one_ne_zero) (by positivity)] at hle
  have he : T * 1 ≤ T/2 := (mul_le_mul_of_nonneg_left (cost h hl hr) hp.le).trans hle
  linarith

end Elastic.Endpoint
end
