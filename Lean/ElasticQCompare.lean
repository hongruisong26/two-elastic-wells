import ElasticQScale
import ElasticQCell

open MeasureTheory Metric Set Filter
open scoped Topology ENNReal NNReal
noncomputable section
namespace Elastic.QC
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
local notation "B" => ball (0:E) 1
local notation "m" => volume.real (ball (0:E) 1)
local notation "Op" => E →L[ℝ] E
variable {W : Set (E →L[ℝ] E)}

theorem ci {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]
    {f : E → Y} (hf : Continuous f) (x:E) (t:ℝ) : IntegrableOn f (ball x t) :=
  (hf.continuousOn.integrableOn_compact (isCompact_closedBall x t)).mono_set ball_subset_closedBall

theorem compare_local (W : Set (E →L[ℝ] E)) {P : E → E →L[ℝ] E} (hP : Continuous P)
    {x:E} {t δ:ℝ} {g : E → E} (hg : ContDiff ℝ 1 g)
    (hδ : ∀ y ∈ ball x t, dist (P y) (P x) ≤ δ)
    (hb : (∫ y in ball x t, infDist (P x + fderiv ℝ g y) W) ≤
         volume.real (ball x t) * (cell W (P x) + δ)) :
    (∫ y in ball x t, infDist (P y + fderiv ℝ g y) W) ≤
      ∫ y in ball x t, (cell W (P y) + 3*δ) := by
  let c := fun y => infDist (P x + fderiv ℝ g y) W
  let f := fun y => infDist (P y + fderiv ℝ g y) W
  let v := fun y => cell W (P y) + 3*δ
  have ic : IntegrableOn c (ball x t) := ci (cont_cost hg W (P x)) x t
  have iv : IntegrableOn v (ball x t) := ci (((lip W).continuous.comp hP).add continuous_const) x t
  have iF : IntegrableOn f (ball x t) :=
    ci ((lipschitz_infDist_pt (s:=W)).continuous.comp
      (hP.add (hg.continuous_fderiv one_ne_zero))) x t
  have h₁ : (∫ y in ball x t, f y) ≤ ∫ y in ball x t, c y + δ := by
    apply integral_mono_ae iF (ic.add (integrableOn_const measure_ball_lt_top.ne))
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    exact (dist_shift W (P y) (P x) _).trans (add_le_add le_rfl (hδ y hy))
  have h₂ : (∫ _y in ball x t, cell W (P x) + 2*δ) ≤ ∫ y in ball x t, v y := by
    apply integral_mono_ae (integrableOn_const measure_ball_lt_top.ne) iv
    filter_upwards [ae_restrict_mem measurableSet_ball] with y hy
    have h := variation W (P x) (P y)
    rw [dist_comm] at h
    change _ ≤ cell W (P y) + 3*δ
    linarith only [h,hδ y hy]
  rw [integral_add ic (integrableOn_const measure_ball_lt_top.ne),setIntegral_const,smul_eq_mul] at h₁
  rw [setIntegral_const,smul_eq_mul] at h₂
  apply h₁.trans
  apply (add_le_add hb le_rfl).trans
  apply le_trans _ h₂
  exact le_of_eq (by ring)

theorem localize (W : Set (E →L[ℝ] E)) {P : E → E →L[ℝ] E} (hP : Continuous P)
    (x:E) {δ ε : ℝ} (hd : 0 < δ) (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ t : ℝ, 0<t → t ≤ r → ∃ g : E→E, ContDiff ℝ 1 g ∧
      tsupport g ⊆ ball x t ∧ (∀ y, ‖g y‖ ≤ ε) ∧
      (∫ y in ball x t, infDist (P y + fderiv ℝ g y) W) ≤
        ∫ y in ball x t, (cell W (P y) + 3*δ) := by
  obtain ⟨u,hu,hs,ha⟩ := select W (P x) hd
  obtain ⟨r,hr,ins⟩ := insert_cell W (P x) x hu hs he
  obtain ⟨s,hsp,hss⟩ := Metric.continuousAt_iff.mp (hP.continuousAt (x:=x)) δ hd
  refine ⟨min r s,lt_min hr hsp,?_⟩
  intro t ht ht'
  obtain ⟨g,hg,hh,hb,hi⟩ := ins t ht (ht'.trans (min_le_left ..))
  refine ⟨g,hg,hh,hb,compare_local W hP hg ?_ ?_⟩
  · exact fun y hy => (hss (lt_of_lt_of_le (mem_ball.mp hy) (ht'.trans (min_le_right ..)))).le
  · rw [hi]
    apply mul_le_mul_of_nonneg_left _ measureReal_nonneg
    exact (div_le_iff₀ mass).mpr (by rw [mul_comm]; exact ha.le)

end Elastic.QC
end
