import ElasticCov
import Mathlib.MeasureTheory.Integral.Layercake
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
import Mathlib.Tactic.FieldSimp

/-! Exact covariance and vanishing mean of the radial weight. -/
noncomputable section
namespace Elastic.Covariance
open MeasureTheory Measure Filter Set Metric Module
open scoped ENNReal Topology RealInnerProductSpace

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] [Nontrivial E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]
local notation "B" => ball (0:E) 1
local notation "nE" => finrank ℝ E

/-- The tail of the squared norm on the restricted unit ball. -/
theorem radius_tail {t : ℝ} (ht : t ∈ Ioc (0:ℝ) 1) :
    (μ.restrict B).real {x : E | t ≤ ‖x‖ ^ 2} =
      μ.real B - t ^ ((nE:ℝ)/2) * μ.real B := by
  have hs : MeasurableSet {x : E | t ≤ ‖x‖ ^ 2} :=
    measurableSet_le measurable_const (by fun_prop)
  have he : {x : E | t ≤ ‖x‖ ^ 2} ∩ B = B \ ball 0 (Real.sqrt t) := by
    ext x
    simp only [mem_inter_iff,Set.mem_ofPred_eq,Set.mem_sdiff,mem_ball,dist_zero_right,
      Real.lt_sqrt (norm_nonneg _),not_lt]
    exact and_comm
  have hsub : ball (0:E) (Real.sqrt t) ⊆ B :=
    ball_subset_ball (Real.sqrt_le_one.mpr ht.2)
  have hv : μ.real (ball (0:E) (Real.sqrt t)) = t ^ ((nE:ℝ)/2) * μ.real B := by
    rw [measureReal_def,Measure.addHaar_ball μ _ (Real.sqrt_nonneg t),
      ENNReal.toReal_mul,ENNReal.toReal_ofReal (by positivity),Real.sqrt_eq_rpow,
      ← Real.rpow_mul_natCast ht.1.le,show 1 / (2:ℝ) * nE = (nE:ℝ)/2 by ring]
    rfl
  rw [measureReal_restrict_apply hs,he,measureReal_sdiff hsub measurableSet_ball
    measure_ball_lt_top.ne,hv]

theorem radial_second :
    (∫ x in B, ‖x‖ ^ 2 ∂μ) = ((nE:ℝ) / (nE + 2)) * μ.real B := by
  have hi : Integrable (fun x : E => ‖x‖ ^ 2) (μ.restrict B) :=
    ((continuous_id.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0:E) 1)).mono_set ball_subset_closedBall
  have hb : (fun x : E => ‖x‖ ^ 2) ≤ᵐ[μ.restrict B] fun _ => (1:ℝ) := by
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [mem_ball,dist_zero_right] at hx
    exact pow_le_one₀ (norm_nonneg _) hx.le
  have ht := hi.integral_eq_integral_Ioc_meas_le
    (Eventually.of_forall fun _ => sq_nonneg _) hb
  have hq : 0 ≤ (nE:ℝ)/2 := by positivity
  have hr : IntegrableOn (fun t : ℝ => t ^ ((nE:ℝ)/2)) (Ioc (0:ℝ) 1) :=
    ((Real.continuous_rpow_const hq).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  calc
    _ = ∫ t in Ioc (0:ℝ) 1, (μ.restrict B).real {x : E | t ≤ ‖x‖ ^ 2} := ht
    _ = ∫ t in Ioc (0:ℝ) 1, μ.real B - t ^ ((nE:ℝ)/2) * μ.real B :=
      setIntegral_congr_fun measurableSet_Ioc (fun _ h => radius_tail μ h)
    _ = _ := by
      rw [integral_sub (integrableOn_const (by rw [Real.volume_Ioc]; exact ENNReal.ofReal_ne_top)) (hr.mul_const _),
        setIntegral_const,Real.volume_real_Ioc,smul_eq_mul,integral_mul_const,
        ← intervalIntegral.integral_of_le zero_le_one,
        integral_rpow (.inl (by linarith only [hq])),Real.one_rpow,
        Real.zero_rpow (by positivity),sub_zero,max_eq_left zero_le_one]
      field_simp
      ring

theorem centered_weight :
    (∫ x in B, ‖x‖ ^ 2 - (nE:ℝ)/(nE+2) ∂μ) = 0 := by
  have hi : IntegrableOn (fun x : E => ‖x‖ ^ 2) B μ :=
    ((continuous_id.norm.pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0:E) 1)).mono_set ball_subset_closedBall
  rw [integral_sub hi (integrableOn_const measure_ball_lt_top.ne),radial_second,
    setIntegral_const,smul_eq_mul,mul_comm,sub_self]

set_option maxHeartbeats 650000 in
/-- The scalar in isotropy is exactly the ball's mass divided by n+2. -/
theorem exact_isotropy (e f : E) :
    (∫ x in B, ⟪x,e⟫ * ⟪x,f⟫ ∂μ) = (μ.real B / (nE+2)) * ⟪e,f⟫ := by
  obtain ⟨c,_,h⟩ := isotropy μ
  let b := stdOrthonormalBasis ℝ E
  have hi (i : Fin nE) : IntegrableOn (fun x => ⟪x,b i⟫ ^ 2) B μ :=
    (((continuous_id.inner continuous_const).pow 2).continuousOn.integrableOn_compact
      (isCompact_closedBall (0:E) 1)).mono_set ball_subset_closedBall
  have he (i : Fin nE) : (∫ x in B, ⟪x,b i⟫ ^ 2 ∂μ) = c := by
    simp only [pow_two]
    rw [h,real_inner_self_eq_norm_sq,b.orthonormal.1 i,one_pow,mul_one]
  have hs : (∫ x in B, ‖x‖ ^ 2 ∂μ) = nE * c := by
    calc
      _ = ∫ x in B, ∑ i, ⟪x,b i⟫ ^ 2 ∂μ := by simp only [b.sum_sq_inner_left]
      _ = _ := by
        rw [integral_finsetSum _ (fun i _ => hi i)]
        simp only [he,Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul]
  rw [radial_second] at hs
  have hn : 0 < (nE:ℝ) := by exact_mod_cast (Module.finrank_pos : 0 < nE)
  have hc : c = μ.real B / (nE+2) := by
    apply mul_left_cancel₀ hn.ne'
    rw [← hs]
    ring
  rw [h,hc]

end Elastic.Covariance
