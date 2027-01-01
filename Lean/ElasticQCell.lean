import ElasticVerified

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

def action (W : Set (E →L[ℝ] E)) (A : E →L[ℝ] E) (u:E→E) : ℝ :=
  ∫ x in B, infDist (A + fderiv ℝ u x) W

def costs (W : Set (E →L[ℝ] E)) (A : E →L[ℝ] E) : Set ℝ :=
  {z | ∃ u : E → E, ContDiff ℝ 1 u ∧ tsupport u ⊆ B ∧ action W A u = z}

def cell (W : Set (E →L[ℝ] E)) (A : E →L[ℝ] E) : ℝ :=
  sInf (costs W A) / m

theorem mass : 0 < m := ENNReal.toReal_pos (measure_ball_pos _ _ zero_lt_one).ne'
  measure_ball_lt_top.ne

theorem costs_zero (W : Set (E →L[ℝ] E)) (A : E →L[ℝ] E) :
    m * infDist A W ∈ costs W A := by
  refine ⟨fun _ => 0,contDiff_const,by simp,?_⟩
  simp [action]

theorem low (W : Set (E →L[ℝ] E)) (A : E →L[ℝ] E) (t : ℝ) (ht : t ∈ costs W A) :
    0 ≤ t := by
  obtain ⟨u,_,_,rfl⟩ := ht
  exact integral_nonneg fun _ => infDist_nonneg

theorem cell_nonneg (W : Set (E →L[ℝ] E)) (A : E →L[ℝ] E) :
    0 ≤ cell W A :=
  div_nonneg (le_csInf ⟨_, costs_zero W A⟩ (low W A)) measureReal_nonneg

theorem cell_le {u : E→E} (hu:ContDiff ℝ 1 u) (hs:tsupport u ⊆ B)
    (W : Set (E →L[ℝ] E)) (A : E →L[ℝ] E) :
    m * cell W A ≤ action W A u := by
  rw [cell,mul_div_cancel₀ _ (mass (E:=E)).ne']
  exact csInf_le ⟨0,fun z hz => low W A z hz⟩ ⟨_,hu,hs,rfl⟩

theorem cell_dist (W : Set (E →L[ℝ] E)) (A : E →L[ℝ] E) :
    cell W A ≤ infDist A W := by
  rw [cell,div_le_iff₀ mass,mul_comm]
  exact csInf_le ⟨0,fun z hz => low W A z hz⟩ (costs_zero W A)

theorem select (W : Set (E →L[ℝ] E)) (A : E →L[ℝ] E) {δ : ℝ} (hd : 0 < δ) :
    ∃ u : E→E, ContDiff ℝ 1 u ∧ tsupport u ⊆ B ∧ action W A u < m * (cell W A + δ) := by
  have he : sInf (costs W A) < m * (cell W A + δ) := by
    rw [mul_add,cell,mul_div_cancel₀ _ (mass (E:=E)).ne']
    exact lt_add_of_pos_right _ (mul_pos mass hd)
  obtain ⟨_,⟨u,hu,hs,rfl⟩,hlt⟩ := exists_lt_of_csInf_lt ⟨_,costs_zero W A⟩ he
  exact ⟨u,hu,hs,hlt⟩

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem cont_cost {u:E→E} (hu:ContDiff ℝ 1 u) (W : Set (E →L[ℝ] E)) (A : E →L[ℝ] E) :
    Continuous (fun x => infDist (A + fderiv ℝ u x) W) :=
  (lipschitz_infDist_pt (s:=W)).continuous.comp ((continuous_const (y:=A)).add (hu.continuous_fderiv one_ne_zero))

omit [FiniteDimensional ℝ E] [BorelSpace E] [MeasurableSpace E] in
theorem dist_shift (W : Set (E →L[ℝ] E)) (A D T : E →L[ℝ] E) :
    infDist (A+T) W ≤ infDist (D+T) W + dist A D := by
  have ht := (lipschitz_infDist_pt (s:=W)).dist_le_mul (A+T) (D+T)
  rw [Real.dist_eq,NNReal.coe_one,one_mul,dist_add_right] at ht
  linarith [(abs_le.mp ht).2]

theorem variation (W : Set (E →L[ℝ] E)) (A D : E →L[ℝ] E) :
    cell W A ≤ cell W D + dist A D := by
  apply sub_le_iff_le_add.mp
  change _ ≤ sInf (costs W D) / m
  rw [le_div_iff₀ mass]
  apply le_csInf ⟨_,costs_zero W D⟩
  rintro _ ⟨u,hu,hs,rfl⟩
  have hi (F:E →L[ℝ] E) := ((cont_cost hu W F).continuousOn.integrableOn_compact
    (μ := volume) (isCompact_closedBall (0:E) 1)).mono_set ball_subset_closedBall
  have hj := integral_mono (hi A)
    ((hi D).add (integrableOn_const (C:=dist A D) measure_ball_lt_top.ne))
    (fun x => dist_shift W A D (fderiv ℝ u x))
  simp only [Pi.add_apply] at hj
  rw [integral_add (hi D) (integrableOn_const measure_ball_lt_top.ne),setIntegral_const,smul_eq_mul] at hj
  have hq := cell_le hu hs W A
  unfold action at hq ⊢
  linarith only [hj,hq]

theorem lip (W : Set (E →L[ℝ] E)) : LipschitzWith 1 (cell W) := by
  apply LipschitzWith.of_dist_le_mul
  intro A D
  rw [Real.dist_eq,NNReal.coe_one,one_mul,abs_le]
  have h := variation W D A
  rw [dist_comm] at h
  constructor <;> linarith [variation W A D]

end Elastic.QC
end
