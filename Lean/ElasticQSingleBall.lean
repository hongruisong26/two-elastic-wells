import ElasticQSingleSym

/-! The unit-ball formulation. The original Lipschitz constant is used
only for absolute continuity on segments and almost-everywhere differentiability.
The estimates depend on the essential bound of the gradient. -/
noncomputable section
namespace Elastic.QSingle
open MeasureTheory Measure Metric Module Filter Set Elastic.Rank Elastic.MetricLink Elastic.Analysis
open scoped RealInnerProductSpace NNReal ENNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E]
local notation "B" => ball (0:E) 1
local notation "pE" => (1 + 1 / ((finrank ℝ E:ℝ)+1) : ℝ)

omit [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] in
theorem chord_lip {x y : E} {v : E → E} {K L : ℝ≥0}
    (hx : x ∈ B) (hy : y ∈ B) (hv : LipschitzOnWith K v B)
    (hd : ∀ᵐ t : ℝ ∂volume, t ∈ Ioc 0 1 →
      ∃ D : E →L[ℝ] E, HasFDerivAt v D (arc x y t) ∧ ‖D‖ ≤ L) :
    dist (v y) (v x) ≤ (L:ℝ) * dist y x := by
  let g := fun t => ⟪v y - v x, v (arc x y t)⟫
  have hm : Set.MapsTo (arc x y) (Set.uIcc 0 1) B := by
    rw [Set.uIcc_of_le zero_le_one]
    intro t ht
    rw [arc_eq]
    exact convex_ball _ _ hx hy (sub_nonneg.mpr ht.2) ht.1 (by ring)
  have hg : AbsolutelyContinuousOnInterval g 0 1 := by
    have hl := (LipschitzWith.const (α := ℝ) x).add
      (ContinuousLinearMap.toSpanSingleton ℝ (y - x)).lipschitzWith
    exact (((innerSL ℝ (v y - v x)).lipschitzWith.lipschitzOnWith).comp
      (hv.comp hl.lipschitzOnWith hm) (Set.mapsTo_univ _ _)).absolutelyContinuousOnInterval
  have h1 : ⟪v y - v x, v y - v x⟫ = ∫ t in Ioc (0 : ℝ) 1, deriv g t := by
    rw [← intervalIntegral.integral_of_le zero_le_one, hg.integral_deriv_eq_sub]
    rw [inner_sub_right]
    simp [g,arc]
  rw [dist_eq_norm,dist_eq_norm]
  rcases (norm_nonneg (v y-v x)).eq_or_lt with h|hp
  · rw [← h]
    positivity
  apply (mul_le_mul_iff_right₀ hp).mp
  rw [← sq,← real_inner_self_eq_norm_sq,h1]
  let T := volume.restrict (Ioc (0:ℝ) 1)
  have : IsFiniteMeasure T := by unfold T; infer_instance
  have ht : T.real univ = 1 := by simp [T,measureReal_restrict_apply,Real.volume_real_Ioc]
  calc
    _ ≤ ‖∫ t, deriv g t ∂T‖ := le_abs_self _
    _ ≤ ∫ t, ‖deriv g t‖ ∂T := norm_integral_le_integral_norm _
    _ ≤ ∫ _t, ‖v y-v x‖ * ((L:ℝ)*‖y-x‖) ∂T := by
      apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
        (integrable_const _)
      filter_upwards [ae_restrict_of_ae hd,ae_restrict_mem measurableSet_Ioc] with t h ht'
      obtain ⟨D,hD,hb⟩ := h ht'
      have hA : HasDerivAt (arc x y) (y-x) t := by
        simpa only [one_smul] using! ((hasDerivAt_id' t).smul_const (y-x)).const_add x
      have h' : HasDerivAt g ⟪v y-v x,D (y-x)⟫ t := by
        simpa only [inner_zero_left,add_zero] using!
          (hasDerivAt_const t (v y-v x)).inner ℝ (hD.comp_hasDerivAt t hA)
      rw [h'.deriv,Real.norm_eq_abs]
      exact (abs_real_inner_le_norm _ _).trans
        (mul_le_mul_of_nonneg_left (D.le_of_opNorm_le hb _) (norm_nonneg _))
    _ = _ := by rw [integral_const,ht,one_smul]

variable (μ : Measure E) [Measure.IsAddHaarMeasure μ]

/-- Recover the sharp Lipschitz bound on the open ball from an a.e.
operator-norm bound. This also works when the prescribed bound is zero. -/
theorem ball_lip {v : E → E} {K L : ℝ≥0} (hv : LipschitzOnWith K v B)
    (hF : ∀ᵐ x ∂μ.restrict B, ‖fderiv ℝ v x‖ ≤ L) : LipschitzOnWith L v B := by
  let G := fun x => x ∈ B → DifferentiableAt ℝ v x ∧ ‖fderiv ℝ v x‖ ≤ L
  have hG : ∀ᵐ x ∂μ, G x := by
    filter_upwards [hv.ae_differentiableWithinAt_of_mem,ae_imp_of_ae_restrict hF] with x hx hg
    intro hx'
    exact ⟨(hx hx').differentiableAt (isOpen_ball.mem_nhds hx'),hg hx'⟩
  let N := toMeasurable μ {x | ¬ G x}
  have hm : MeasurableSet N := measurableSet_toMeasurable _ _
  have hN : μ N = 0 := by
    unfold N
    rw [measure_toMeasurable]
    exact ae_iff.mp hG
  let d := fun z : E × E => dist (v z.2) (v z.1)
  let D := fun z : E × E => (L:ℝ) * dist z.2 z.1
  have hd : ContinuousOn d (B ×ˢ B) := by
    have h₂ : ContinuousOn (fun z : E × E => v z.2) (B ×ˢ B) :=
      hv.continuousOn.comp continuous_snd.continuousOn (fun _ hz => hz.2)
    have h₁ : ContinuousOn (fun z : E × E => v z.1) (B ×ˢ B) :=
      hv.continuousOn.comp continuous_fst.continuousOn (fun _ hz => hz.1)
    unfold d
    simp only [dist_eq_norm]
    exact (h₂.sub h₁).norm
  have hD : Continuous D := by unfold D; fun_prop
  have he : (fun z => max (d z) (D z)) =ᵐ[(μ.prod μ).restrict (B ×ˢ B)] D := by
    rw [← Measure.prod_restrict]
    have : IsFiniteMeasure (μ.restrict B) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
    filter_upwards [quasiMeasurePreserving_fst.ae (ae_restrict_mem measurableSet_ball),
      quasiMeasurePreserving_snd.ae (ae_restrict_mem measurableSet_ball),
      null_on_chords (U := B) hm hN] with z hx hy hz
    apply max_eq_right
    apply chord_lip hx hy hv
    filter_upwards [hz] with t ht
    intro hti
    have ha : arc z.1 z.2 t ∈ B := by
      rw [arc_eq]
      exact convex_ball _ _ hx hy (sub_nonneg.mpr hti.2) hti.1.le (by ring)
    have hg : G (arc z.1 z.2 t) := by
      by_contra h
      exact ht (subset_toMeasurable μ _ h)
    exact ⟨_,(hg ha).1.hasFDerivAt,(hg ha).2⟩
  have hall := Measure.eqOn_open_of_ae_eq he (isOpen_ball.prod isOpen_ball)
    (hd.sup hD.continuousOn) hD.continuousOn
  apply LipschitzOnWith.of_dist_le_mul
  intro x hx y hy
  exact max_eq_right_iff.mp (hall (show (y,x) ∈ B ×ˢ B from ⟨hy,hx⟩))

variable [Nontrivial E]

/-- The constant is chosen before the initial Lipschitz bound. All the
averages use only the given map and its derivative in the open ball. -/
theorem ball_full {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
    (μ : Measure E) [Measure.IsAddHaarMeasure μ] (L : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ v : E → E, (∃ K : ℝ≥0, LipschitzOnWith K v B) →
      (∀ᵐ x ∂μ.restrict B, ‖encode b (fderiv ℝ v x)‖ ≤ L) →
      ∃ Q ∈ SO E,
        (⨍ x in B, ‖encode b (Q-fderiv ℝ v x)‖ ^ 2 +
          ‖encode b (symPart Q (fderiv ℝ v x))‖ ∂μ) ≤
          C * (⨍ x in B, infDist (encode b (fderiv ℝ v x)) (encode b '' SO E) ∂μ) ∧
        (⨍ x in B, ‖Q x - (v x - ⨍ y in B, v y ∂μ)‖ ^ 2 ∂μ) ≤
          C * (⨍ x in B, infDist (encode b (fderiv ℝ v x)) (encode b '' SO E) ∂μ) ^ pE := by
  obtain ⟨C,hC,h⟩ := full b μ (lipschitzExtensionConstant E * L)
  refine ⟨C,hC,?_⟩
  rintro v ⟨K,hv⟩ hF
  have hL : LipschitzOnWith L v B :=
    ball_lip μ hv (hF.mono fun x hx => (dominates b _).trans hx)
  obtain ⟨w,hw,he⟩ := hL.extend_finite_dimension
  obtain ⟨Q,hQ,hg,hd⟩ := h w hw
  have hder (x : E) (hx : x ∈ B) : fderiv ℝ v x = fderiv ℝ w x := by
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy using he hy
  have ha : (⨍ y in B, v y ∂μ) = ⨍ y in B, w y ∂μ :=
    setAverage_congr_fun measurableSet_ball (Eventually.of_forall fun _ hy => he hy)
  have hcost : (⨍ x in B, infDist (encode b (fderiv ℝ v x)) (encode b '' SO E) ∂μ) =
      ⨍ x in B, infDist (encode b (fderiv ℝ w x)) (encode b '' SO E) ∂μ := by
    apply setAverage_congr_fun measurableSet_ball
    filter_upwards with x hx
    rw [hder x hx]
  refine ⟨Q,hQ,?_⟩
  rw [hcost,ha]
  constructor
  · refine le_trans (le_of_eq ?_) hg
    apply setAverage_congr_fun measurableSet_ball
    filter_upwards with x hx
    rw [hder x hx]
  · refine le_trans (le_of_eq ?_) hd
    apply setAverage_congr_fun measurableSet_ball
    filter_upwards with x hx
    rw [he hx]

end Elastic.QSingle
