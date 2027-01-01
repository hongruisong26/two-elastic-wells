import ElasticCovExact
import Mathlib.Analysis.Normed.Module.Ball.Pointwise
import ElasticMoment
import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace

/-! A ball formulation of the radial spectral gap. It uses decay on
concentric balls and avoids any trace at the boundary of the unit ball. -/
noncomputable section
namespace Elastic.Covariance
open MeasureTheory Measure Filter Set Metric Module
open scoped ENNReal Topology RealInnerProductSpace Pointwise

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  (μ : Measure E) [Measure.IsAddHaarMeasure μ]
local notation "B" => ball (0:E) 1
local notation "I" => Ioc (0:ℝ) 1
local notation "nE" => finrank ℝ E

/-- Converse layer-cake calculation for a signed L¹ density. -/
theorem localization {g : E → ℝ} (hg : IntegrableOn g B μ) :
    (∫ x in B, (1 - ‖x‖ ^ 2) * g x ∂μ) =
      ∫ r in I, (∫ x in ball (0:E) r, g x ∂μ) * (2 * r) := by
  let F := fun (x : E) (r : ℝ) => if ‖x‖ < r then g x * (2 * r) else 0
  have hm : MeasurableSet {p : E × ℝ | ‖p.1‖ < p.2} :=
    measurableSet_lt measurable_fst.norm measurable_snd
  have hi : IntegrableOn (fun r : ℝ => 2 * r) I :=
    ((continuous_const.mul continuous_id).continuousOn.integrableOn_compact
      isCompact_Icc).mono_set Ioc_subset_Icc_self
  have hf : Integrable (Function.uncurry F) ((μ.restrict B).prod (volume.restrict I)) := by
    apply ((hg.mul_prod hi).indicator hm).congr
    filter_upwards with p
    by_cases h : ‖p.1‖ < p.2
    · rw [indicator_of_mem (show p ∈ {p : E × ℝ | ‖p.1‖ < p.2} from h)]
      exact (ite_eq_left h).symm
    · rw [indicator_of_notMem (show p ∉ {p : E × ℝ | ‖p.1‖ < p.2} from h)]
      exact (ite_eq_right h).symm
  have he (x : E) (hx : x ∈ B) :
      (∫ r in I, F x r) = (1 - ‖x‖ ^ 2) * g x := by
    have h : F x = (Ioi ‖x‖).indicator (fun r : ℝ => g x * (2*r)) := by
      ext r
      by_cases hr : ‖x‖ < r
      · rw [indicator_of_mem (show r ∈ Ioi ‖x‖ from hr)]
        exact ite_eq_left hr
      · rw [indicator_of_notMem (show r ∉ Ioi ‖x‖ from hr)]
        exact ite_eq_right hr
    rw [mem_ball,dist_zero_right] at hx
    rw [h,setIntegral_indicator measurableSet_Ioi,Ioc_inter_Ioi,max_eq_right (norm_nonneg _),
      integral_const_mul,integral_const_mul,← intervalIntegral.integral_of_le hx.le,integral_id]
    ring
  have hr (r : ℝ) (hr : r ∈ I) :
      (∫ x in B, F x r ∂μ) = (∫ x in ball (0:E) r, g x ∂μ) * (2*r) := by
    have hh : (fun x => F x r) = (ball (0:E) r).indicator (fun x => g x * (2 * r)) := by
      funext x
      simp only [F,Set.indicator,mem_ball,dist_zero_right]
    rw [hh,setIntegral_indicator measurableSet_ball,
      inter_eq_right.mpr (ball_subset_ball hr.2),integral_mul_const]
  have : IsFiniteMeasure (μ.restrict B) := isFiniteMeasure_restrict.mpr measure_ball_lt_top.ne
  calc
    _ = ∫ x in B, ∫ r in I, F x r ∂volume ∂μ :=
      setIntegral_congr_fun measurableSet_ball (fun x hx => (he x hx).symm)
    _ = ∫ r in I, ∫ x in B, F x r ∂μ := integral_integral_swap hf
    _ = _ := setIntegral_congr_fun measurableSet_Ioc (fun r h => hr r h)

/-- A homogeneous integrand has exactly the expected concentric-ball profile. -/
theorem homogeneous_mass {g : E → ℝ} {d : ℕ}
    (hd : ∀ r : ℝ, 0 < r → ∀ x : E, g (r • x) = r ^ d * g x)
    {r : ℝ} (hr : 0 < r) :
    (∫ x in ball (0:E) r, g x ∂μ) = r ^ (nE+d) * (∫ x in B, g x ∂μ) := by
  have ht := Measure.setIntegral_comp_smul_of_pos μ g B hr
  simp only [hd r hr, integral_const_mul, smul_unitBall_of_pos hr,smul_eq_mul] at ht
  rw [pow_add,mul_assoc,ht,← mul_assoc,mul_inv_cancel₀ (pow_ne_zero _ hr.ne'),one_mul]

/-- The one-dimensional mass profile integral. -/
theorem profile (d : ℕ) (m : ℝ) :
    (∫ r in I, r ^ d * m * (2*r)) = (2 / ((d:ℝ)+2)) * m := by
  have h (r : ℝ) : r ^ d * m * (2*r) = (2*m) * r ^ (d+1) := by rw [pow_succ]; ring
  simp only [h]
  rw [integral_const_mul,← intervalIntegral.integral_of_le zero_le_one,integral_pow]
  simp only [one_pow,zero_pow (Nat.succ_ne_zero _),sub_zero,Nat.cast_add,Nat.cast_one]
  rw [add_assoc,one_add_one_eq_two]
  ring

/-- A gain of two powers over volume decay gives the precise constant
4 / ((n+2)(n+4)) in the radial moment inequality. -/
theorem gap_of_decay {g : E → ℝ} (hg : IntegrableOn g B μ) (hn : ∀ x, 0 ≤ g x)
    (hd : ∀ r ∈ I, (∫ x in ball (0:E) r, g x ∂μ) ≤ r ^ (nE+2) * (∫ x in B, g x ∂μ)) :
    Elastic.Analysis.gapConst nE * (∫ x in B, g x ∂μ) ≤
      ∫ x in B, (‖x‖ ^ 2 - (nE:ℝ)/(nE+2)) * g x ∂μ := by
  let m := ∫ x in B, g x ∂μ
  have hdec : (∫ x in B, (1 - ‖x‖ ^ 2) * g x ∂μ) ≤ 2 / ((nE:ℝ)+4) * m := by
    rw [localization μ hg]
    refine le_trans ?_ ((profile (nE+2) m).trans ?_).le
    · have hi : IntegrableOn (fun r : ℝ => r ^ (nE+2) * m * (2*r)) I :=
        ((by fun_prop : Continuous (fun r : ℝ => r ^ (nE+2) * m * (2*r))).continuousOn.integrableOn_compact
          isCompact_Icc).mono_set Ioc_subset_Icc_self
      refine integral_mono_of_nonneg ?_ hi ?_
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        exact mul_nonneg (integral_nonneg hn) (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) hr.1.le)
      · filter_upwards [ae_restrict_mem measurableSet_Ioc] with r hr
        exact mul_le_mul_of_nonneg_right (hd r hr) (mul_nonneg (show (0:ℝ) ≤ 2 by norm_num) hr.1.le)
    · push_cast
      ring
  have hmask : IntegrableOn (fun x => (1 - ‖x‖ ^ 2) * g x) B μ := by
    apply hg.bdd_mul (c := 1)
      (by fun_prop : Measurable (fun x : E => 1 - ‖x‖ ^ 2)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [mem_ball,dist_zero_right] at hx
    rw [Real.norm_eq_abs,abs_le]
    have hl := pow_le_one₀ (norm_nonneg _) hx.le (n := 2)
    constructor <;> linarith only [hl,sq_nonneg ‖x‖]
  have he (x : E) : (‖x‖ ^ 2 - (nE:ℝ)/(nE+2)) * g x =
      (1 - (nE:ℝ)/(nE+2))*g x - (1 - ‖x‖ ^ 2)*g x := by ring
  have hconst : Elastic.Analysis.gapConst nE =
      (1 - (nE:ℝ)/(nE+2)) - 2 / ((nE:ℝ)+4) := by
    unfold Elastic.Analysis.gapConst
    field_simp
    ring
  simp only [he]
  rw [integral_sub (hg.const_mul _) hmask,integral_const_mul,hconst,sub_mul]
  exact sub_le_sub_left hdec _

/-- For a single homogeneous term, the radial second moment is exact.
The integrand can have either sign. -/
theorem homogeneous_second {g : E → ℝ} {d : ℕ} (hg : IntegrableOn g B μ)
    (hd : ∀ r : ℝ, 0 < r → ∀ x : E, g (r • x) = r ^ d * g x) :
    (∫ x in B, ‖x‖ ^ 2 * g x ∂μ) =
      ((↑(nE+d):ℝ) / ((↑(nE+d):ℝ)+2)) * (∫ x in B, g x ∂μ) := by
  have he := localization μ hg
  have hb : (∫ r in I, (∫ x in ball (0:E) r, g x ∂μ) * (2 * r)) =
      (2 / ((↑(nE+d):ℝ)+2)) * (∫ x in B, g x ∂μ) := by
    refine Eq.trans (setIntegral_congr_fun measurableSet_Ioc ?_) (profile _ _)
    intro r hr
    exact congrArg (fun y => y * (2*r)) (homogeneous_mass μ hd hr.1)
  have hi : IntegrableOn (fun x => ‖x‖ ^ 2 * g x) B μ := by
    apply hg.bdd_mul (c := 1)
      (by fun_prop : Measurable (fun x : E => ‖x‖ ^ 2)).aestronglyMeasurable
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [mem_ball,dist_zero_right] at hx
    rw [Real.norm_of_nonneg (sq_nonneg _)]
    exact pow_le_one₀ (norm_nonneg _) hx.le
  simp only [sub_mul,one_mul] at he
  rw [integral_sub hg hi,hb] at he
  have hc : (↑(nE+d):ℝ) / ((↑(nE+d):ℝ)+2) = 1 - 2/((↑(nE+d):ℝ)+2) := by
    field_simp
    ring
  rw [hc,sub_mul,one_mul,← he,sub_sub_cancel]

omit [BorelSpace E] [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
/-- It suffices to have a power series for the energy on each strict
subball. There is no summability assumption at radius one. -/
theorem decay_of_local_series {g : E → ℝ} (hg : IntegrableOn g B μ) (hn : ∀ x, 0 ≤ g x)
    {a : ℕ → ℝ} (ha : ∀ j, 0 ≤ a j)
    (expansion : ∀ r ∈ Ioo (0:ℝ) 1, HasSum (fun j => r ^ (nE + 2 + 2*j) * a j)
      (∫ x in ball (0:E) r, g x ∂μ)) (r : ℝ) (hr : r ∈ I) :
    (∫ x in ball (0:E) r, g x ∂μ) ≤ r ^ (nE+2) * (∫ x in B, g x ∂μ) := by
  rcases hr.2.eq_or_lt with h|hl
  · simp [h]
  let F := fun t => ∫ x in ball (0:E) t, g x ∂μ
  have hp : 0 < r := hr.1
  have hm (s : ℝ) (h : s ∈ Ioo r 1) : s ^ (nE+2) * F r ≤ r ^ (nE+2) * F 1 := by
    have hs := hp.trans h.1
    have hmass : F s ≤ F 1 :=
      setIntegral_mono_set hg (Eventually.of_forall hn) (Eventually.of_forall
        (fun _ hx => ball_subset_ball h.2.le hx))
    refine le_trans ?_ (mul_le_mul_of_nonneg_left hmass (pow_nonneg hp.le _))
    apply hasSum_le _ ((expansion r ⟨hp,hl⟩).mul_left _) ((expansion s ⟨hs,h.2⟩).mul_left _)
    intro j
    rw [pow_add r (nE+2) (2*j),pow_add s (nE+2) (2*j),
      mul_assoc (r ^ (nE+2)),mul_assoc (s ^ (nE+2)),mul_left_comm (s ^ (nE+2))]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left
      (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ hp.le h.1.le _) (ha j))
      (pow_nonneg hs.le _)) (pow_nonneg hp.le _)
  have ht : Tendsto (fun s : ℝ => s ^ (nE+2) * F r) (𝓝[<] 1) (𝓝 (F r)) := by
    have hid : Tendsto (fun s : ℝ => s) (𝓝[<] 1) (𝓝 1) :=
      tendsto_id.mono_left nhdsWithin_le_nhds
    simpa only [one_pow,one_mul] using (hid.pow (nE+2)).mul_const (F r)
  apply le_of_tendsto ht
  filter_upwards [Ioo_mem_nhdsLT hl] with s hs using hm s hs

variable {Y : Type*} [NormedAddCommGroup Y] [NormedSpace ℝ Y]

/-- Orthogonal expansion on interior balls and homogeneity of each mode
imply the radial spectral gap with the exact paper constant. -/
theorem gap_of_local_modes {F : E → Y} (hg : IntegrableOn (fun x => ‖F x‖ ^ 2) B μ)
    (P : ℕ → E → Y)
    (hp : ∀ j, ∀ r : ℝ, 0 < r → ∀ x, P j (r • x) = r ^ (j+1) • P j x)
    (expansion : ∀ r ∈ Ioo (0:ℝ) 1,
      HasSum (fun j => ∫ x in ball (0:E) r, ‖P j x‖ ^ 2 ∂μ)
        (∫ x in ball (0:E) r, ‖F x‖ ^ 2 ∂μ)) :
    Elastic.Analysis.gapConst nE * (∫ x in B, ‖F x‖ ^ 2 ∂μ) ≤
      ∫ x in B, (‖x‖ ^ 2 - (nE:ℝ)/(nE+2)) * ‖F x‖ ^ 2 ∂μ := by
  let a := fun j => ∫ x in B, ‖P j x‖ ^ 2 ∂μ
  have ha : ∀ j, 0 ≤ a j := fun _ => integral_nonneg fun _ => sq_nonneg _
  apply gap_of_decay μ hg (fun _ => sq_nonneg _)
  apply decay_of_local_series μ hg (fun _ => sq_nonneg _) ha
  intro r hr
  refine (expansion r hr).congr_fun ?_
  intro j
  have hhom (s : ℝ) (hs : 0 < s) (x : E) :
      ‖P j (s • x)‖ ^ 2 = s ^ (2+2*j) * ‖P j x‖ ^ 2 := by
    rw [hp j s hs,norm_smul,Real.norm_of_nonneg (by positivity),mul_pow,
      ← pow_mul,show (j+1)*2 = 2+2*j by omega]
  rw [homogeneous_mass μ hhom hr.1,← Nat.add_assoc]

end Elastic.Covariance
