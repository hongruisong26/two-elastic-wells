import ElasticQSingleBall

/-! The displacement itself and its Fréchet derivative, as in the
statement of the single-well displacement lemma. -/
noncomputable section
namespace Elastic.QSingle
open MeasureTheory Measure Metric Module Filter Set Elastic.Rank Elastic.MetricLink
open scoped RealInnerProductSpace NNReal ENNReal Topology
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [FiniteDimensional ℝ E] [MeasurableSpace E] [BorelSpace E] [Nontrivial E]
  {ι : Type*} [Fintype ι] (b : OrthonormalBasis ι ℝ E)
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]
local notation "B" => ball (0:E) 1
local notation "J" => encode b
local notation "pE" => (1 + 1 / ((finrank ℝ E:ℝ)+1) : ℝ)
local notation "adj" => ContinuousLinearMap.adjoint

def symmetric (A : E →L[ℝ] E) := (2:ℝ)⁻¹ • (A + adj A)

set_option maxHeartbeats 850000 in
theorem ball_displacement (L : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : E → E, (∃ K : ℝ≥0, LipschitzOnWith K f B) →
      (∀ᵐ x ∂μ.restrict B, ‖J (fderiv ℝ f x)‖ ≤ L) →
      ∃ Q ∈ SO E,
        let v := fun x => x - adj Q (f x - ⨍ y in B, f y ∂μ)
        (⨍ x in B, ‖J (fderiv ℝ v x)‖ ^ 2 + ‖J (symmetric (fderiv ℝ v x))‖ ∂μ) ≤
          C * (⨍ x in B, infDist (J (fderiv ℝ f x)) (J '' SO E) ∂μ) ∧
        (⨍ x in B, ‖v x‖ ^ 2 ∂μ) ≤
          C * (⨍ x in B, infDist (J (fderiv ℝ f x)) (J '' SO E) ∂μ) ^ pE := by
  obtain ⟨C,hC,h⟩ := ball_full b μ L
  refine ⟨C,hC,?_⟩
  rintro f ⟨K,hf⟩ hF
  obtain ⟨Q,hQ,hg,hd⟩ := h f ⟨K,hf⟩ hF
  let U := (⟨Q.toLinearMap,hQ.2⟩ : E →ₗᵢ[ℝ] E).toLinearIsometryEquiv rfl
  have hi (x : E) : adj Q (Q x) = x := by
    change adj (U : E →L[ℝ] E) (U x) = x
    rw [LinearIsometryEquiv.adjoint_eq_symm]
    exact U.symm_apply_apply x
  have hn (x : E) : ‖adj Q x‖ = ‖x‖ := by
    change ‖adj (U : E →L[ℝ] E) x‖ = ‖x‖
    rw [LinearIsometryEquiv.adjoint_eq_symm]
    exact U.symm.norm_map x
  let d := ⨍ y in B, f y ∂μ
  let v := fun x => x - adj Q (f x-d)
  have he : v = fun x => adj Q (Q x - (f x-d)) := by
    funext x
    rw [map_sub,hi]
  have hv : ∀ᵐ x ∂μ.restrict B, fderiv ℝ v x = (adj Q).comp (Q-fderiv ℝ f x) := by
    filter_upwards [ae_restrict_of_ae hf.ae_differentiableWithinAt_of_mem,
      ae_restrict_mem measurableSet_ball] with x hx hx'
    have hf' := (hx hx').differentiableAt (isOpen_ball.mem_nhds hx')
    rw [he]
    exact ((adj Q).hasFDerivAt.comp x
      (Q.hasFDerivAt.sub (hf'.hasFDerivAt.sub_const d))).fderiv
  refine ⟨Q,hQ,le_trans (le_of_eq ?_) hg,le_trans (le_of_eq ?_) hd⟩
  · apply average_congr
    filter_upwards [hv] with x hx
    change ‖J (fderiv ℝ v x)‖ ^ 2 + ‖J (symmetric (fderiv ℝ v x))‖ = _
    rw [hx,norm_comp_left b (adj Q) _ hn]
    rfl
  · apply average_congr
    filter_upwards with x
    change ‖v x‖ ^ 2 = ‖Q x - (f x-d)‖ ^ 2
    rw [he,hn]

theorem ball_rotation (L : ℝ≥0) :
    ∃ C : ℝ, 0 < C ∧ ∀ f : E → E, (∃ K : ℝ≥0, LipschitzOnWith K f B) →
      (∀ᵐ x ∂μ.restrict B, ‖J (fderiv ℝ f x)‖ ≤ L) →
      ∃ R ∈ SO E,
        (⨍ x in B, ‖J (fderiv ℝ f x - R)‖ ^ 2 ∂μ) ≤
          C * (⨍ x in B, infDist (J (fderiv ℝ f x)) (J '' SO E) ∂μ) := by
  obtain ⟨C,hC,h⟩ := single μ b (lipschitzExtensionConstant E * L)
  refine ⟨C,hC,?_⟩
  rintro f ⟨K,hf⟩ hF
  have hL : LipschitzOnWith L f B :=
    ball_lip μ hf (hF.mono fun x hx => (dominates b _).trans hx)
  obtain ⟨w,hw,he⟩ := hL.extend_finite_dimension
  obtain ⟨R,hR,hg,_⟩ := h w hw
  have hder (x : E) (hx : x ∈ B) : fderiv ℝ f x = fderiv ℝ w x := by
    apply Filter.EventuallyEq.fderiv_eq
    filter_upwards [isOpen_ball.mem_nhds hx] with y hy using he hy
  refine ⟨R,hR,le_trans (le_of_eq ?_) (hg.trans_eq ?_)⟩
  · apply average_congr
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    simp only [hder x hx,map_sub,norm_sub_rev]
  · apply congrArg (fun t => C * t)
    apply average_congr
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    simp only [hder x hx]

end Elastic.QSingle
