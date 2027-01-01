import ElasticPair
import ElasticTruncate

open MeasureTheory Metric Filter Set Topology
open scoped RealInnerProductSpace NNReal ENNReal
noncomputable section
namespace Elastic.Radial
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def mass (e f x : E) := ⟪x,e⟫^2 + ⟪x,f⟫^2
def cone (k : ℕ) (e f x : E) := (‖x‖^2)^(k-1) * mass e f x
def total (k : ℕ) (x : E) := (‖x‖^2)^k

theorem mass_bounds {x e f : E} (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (hx : x ∈ ball (0:E) 1) : mass e f x ∈ Icc (0:ℝ) 2 := by
  rw [mem_ball,dist_zero_right] at hx
  have h (v : E) (hv : ‖v‖ = 1) : ⟪x,v⟫^2 ≤ 1 := by
    have ha := abs_real_inner_le_norm x v
    rw [hv,mul_one] at ha
    rw [← sq_abs]
    nlinarith [abs_nonneg ⟪x,v⟫]
  exact ⟨by unfold mass; positivity,by unfold mass; linarith [h e he,h f hf]⟩

theorem cone_cover {ι : Type*} [Fintype ι] {e f : ι → E} {b : ℝ}
    (hc : ∀ x, b*‖x‖^2 ≤ ∑ i, mass (e i) (f i) x)
    {k : ℕ} (hk : 0 < k) (x : E) :
    b*total k x ≤ ∑ i, cone k (e i) (f i) x := by
  unfold total cone
  rw [← Finset.mul_sum]
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (hc x) (by positivity : 0 ≤ (‖x‖^2)^(k-1)))
  rw [← mul_assoc, mul_comm _ b, mul_assoc,← pow_succ,Nat.sub_add_cancel hk]

theorem cross_bound {X : Type*} [MeasurableSpace X] {μ : Measure X}
    {u g : X → ℝ} {M s γ : ℝ} (hm : 0 ≤ M) (hs : 0 ≤ s) (hg : 0 ≤ γ)
    (iu : MemLp u 2 μ) (ig : MemLp g 2 μ)
    (eu : (∫ x, (u x)^2 ∂μ) ≤ M*s^(1+2*γ))
    (eg : (∫ x, (g x)^2 ∂μ) ≤ M*s) :
    (∫ x, |u x| * |g x| ∂μ) ≤ M*s^(1+γ) := by
  have hold := integral_mul_le_Lp_mul_Lq_of_nonneg (μ := μ)
    (f := fun x => |u x|) (g := fun x => |g x|) Real.HolderConjugate.two_two
    (Eventually.of_forall (fun _ => abs_nonneg _)) (Eventually.of_forall (fun _ => abs_nonneg _))
    (by simpa using! iu.abs) (by simpa using! ig.abs)
  simp only [Real.rpow_two, sq_abs,← Real.sqrt_eq_rpow] at hold
  refine hold.trans ((mul_le_mul (Real.sqrt_le_sqrt eu) (Real.sqrt_le_sqrt eg)
    (Real.sqrt_nonneg _) (Real.sqrt_nonneg _)).trans ?_)
  have e : M*s^(1+2*γ)*(M*s) = (M*s^(1+γ))^2 := by
    rw [mul_pow,← Real.rpow_two (s^(1+γ)),← Real.rpow_mul hs,
      show (1+γ)*2 = 1+2*γ+1 by ring,
      Real.rpow_add_of_nonneg hs (by positivity : 0 ≤ 1+2*γ) (by positivity : (0:ℝ) ≤ 1),Real.rpow_one]
    ring
  rw [← Real.sqrt_mul (by positivity),e,Real.sqrt_sq (by positivity)]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]
local notation "B" => ball (0:E) 1

/-- The energy data used for one projected displacement (u,v).
The bound on spin is a two-component consequence of the gradient bound. -/
structure Control (μ : Measure E) (χ d u v : E → ℝ) (e f : E) (τ M s γ : ℝ) : Prop where
  lip : ∃ K L, LipschitzWith K u ∧ LipschitzWith L v
  unit1 : ‖e‖ = 1
  unit2 : ‖f‖ = 1
  perp : ⟪e,f⟫ = 0
  signD : ∀ᵐ x ∂μ.restrict B, τ * χ x - M*d x ≤ det u v e f x
  signT : ∀ᵐ x ∂μ.restrict B, mass e f x * (τ * χ x - M*d x) ≤ tangent u v e f x
  disp : MemLp u 2 (μ.restrict B)
  grad : MemLp (spin v e f) 2 (μ.restrict B)
  eu : (∫ x in B, (u x)^2 ∂μ) ≤ M*s^(1+2*γ)
  eg : (∫ x in B, (spin v e f x)^2 ∂μ) ≤ M*s
  it : IntegrableOn (tr u v e f) B μ
  et : (∫ x in B, |tr u v e f x| ∂μ) ≤ M*s

variable {χ d u v : E → ℝ} {e f : E} {τ M s γ : ℝ}

theorem Control.inner (H : Control μ χ d u v e f τ M s γ)
    (hm : 0 ≤ M) (hs : 0 ≤ s) (hg : 0 ≤ γ) (hl : 0 < τ)
    (ic : IntegrableOn χ B μ) (id : IntegrableOn d B μ)
    (hd : ∀ᵐ x ∂μ.restrict B, 0 ≤ d x) (k : ℕ) :
    (∫ x in B, (1-total k x)*χ x ∂μ) ≤
      (2*M/τ)*((∫ x in B, d x ∂μ)+k*s^(1+γ)) := by
  obtain ⟨K,L,hu,hv⟩ := H.lip
  obtain ⟨ir,eq⟩ := radial_minor μ hu hv e f k
  have cs := cross_bound hm hs hg H.disp H.grad H.eu H.eg
  have ip : IntegrableOn (fun x => |u x| * |spin v e f x|) B μ :=
    H.disp.abs.integrable_mul H.grad.abs
  have bd : (∫ x in B, edge k x*u x*spin v e f x ∂μ) ≤
      2*k*(M*s^(1+γ)) := by
    apply le_trans _ (mul_le_mul_of_nonneg_left cs (by positivity : 0 ≤ 2*(k:ℝ)))
    rw [← integral_const_mul]
    apply integral_mono_ae ir (ip.const_mul _)
    filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
    rw [mem_ball,dist_zero_right] at hx
    have hb : (‖x‖ ^ 2) ^ (k-1) ≤ 1 :=
      pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg _) hx.le)
    refine (le_abs_self _).trans ?_
    rw [abs_mul,abs_mul,abs_of_nonneg (show 0 ≤ edge k x by unfold edge; positivity)]
    rw [mul_assoc]
    exact mul_le_mul_of_nonneg_right (mul_le_of_le_one_right (by positivity) hb) (by positivity)
  have iw : IntegrableOn (fun x => weight k x * χ x) B μ := by
    apply Integrable.bdd_mul (c := 1) ic (weight_lip k).continuous.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (weight_mem k x).1]
    exact (weight_mem k x).2
  have aux : (∫ x in B, τ*(weight k x*χ x) ∂μ) ≤
      ∫ x in B, weight k x*det u v e f x + M*d x ∂μ := by
    apply integral_mono_ae (iw.const_mul τ) ((det_int μ hu hv e f k).add (id.const_mul M))
    filter_upwards [H.signD,hd] with x hx hx'
    simp only [Pi.add_apply]
    linarith only [mul_le_mul_of_nonneg_left hx (weight_mem k x).1,
      mul_le_of_le_one_left (mul_nonneg hm hx') (weight_mem k x).2]
  rw [integral_add (det_int μ hu hv e f k) (id.const_mul M),integral_const_mul,
    integral_const_mul,eq] at aux
  have ew : (∫ x in B, (1-total k x)*χ x ∂μ) = (∫ x in B, weight k x*χ x ∂μ) := by
    apply setIntegral_congr_fun measurableSet_ball
    intro x hx
    rw [mem_ball,dist_zero_right] at hx
    simp only [weight_in k hx.le,total]
  rw [ew, div_mul_eq_mul_div]
  apply (le_div_iff₀ hl).mpr
  linarith only [aux,bd,mul_nonneg hm (integral_nonneg_of_ae hd)]

omit [FiniteDimensional ℝ E] [μ.IsAddHaarMeasure] in
theorem cone_int (he : ‖e‖ = 1) (hf : ‖f‖ = 1)
    (ic : IntegrableOn χ B μ) (k : ℕ) :
    IntegrableOn (fun x => cone k e f x * χ x) B μ := by
  apply Integrable.bdd_mul (c := 2) ic
    ((show Continuous (cone k e f) by unfold cone mass; fun_prop).aestronglyMeasurable)
  filter_upwards [ae_restrict_mem measurableSet_ball] with x hx
  have hz := mass_bounds he hf hx
  rw [mem_ball,dist_zero_right] at hx
  unfold cone
  rw [Real.norm_eq_abs,abs_of_nonneg (mul_nonneg (by positivity) hz.1)]
  exact (mul_le_of_le_one_left hz.1
    (pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg _) hx.le))).trans hz.2

theorem Control.outer (H : Control μ χ d u v e f τ M s γ)
    (hm : 0 ≤ M) (hs : 0 ≤ s) (hl : 0 < τ)
    (ic : IntegrableOn χ B μ) (id : IntegrableOn d B μ)
    (hd : ∀ᵐ x ∂μ.restrict B, 0 ≤ d x) {k : ℕ} (hk : 0 < k) :
    (∫ x in B, cone k e f x * χ x ∂μ) ≤
      (2*M/τ)*((∫ x in B, d x ∂μ)+s/k) := by
  obtain ⟨K,L,hu,hv⟩ := H.lip
  have hk' : 0 < (k:ℝ) := by positivity
  obtain ⟨ir,eq⟩ := radial_trace μ hu hv H.unit1 H.unit2 H.perp k
  have iw : IntegrableOn (fun x => weight k x * tr u v e f x) B μ := by
    apply Integrable.bdd_mul (c := 1) H.it (weight_lip k).continuous.aestronglyMeasurable
    filter_upwards with x
    rw [Real.norm_eq_abs,abs_of_nonneg (weight_mem k x).1]
    exact (weight_mem k x).2
  have he : (∫ x in B, edge k x * tangent u v e f x ∂μ) ≤ M*s := by
    rw [← eq]
    refine le_trans (integral_mono_ae iw H.it.abs ?_) H.et
    filter_upwards with x
    exact (mul_le_mul_of_nonneg_left (le_abs_self _) (weight_mem k x).1).trans
      (mul_le_of_le_one_left (abs_nonneg _) (weight_mem k x).2)
  have aux : (∫ x in B, (2*(k:ℝ)*τ)*(cone k e f x * χ x) ∂μ) ≤
      ∫ x in B, edge k x * tangent u v e f x + (4*(k:ℝ)*M)*d x ∂μ := by
    apply integral_mono_ae ((cone_int H.unit1 H.unit2 ic k).const_mul _)
      (ir.add (id.const_mul _))
    filter_upwards [H.signT,hd,ae_restrict_mem measurableSet_ball] with x hx hx' hx''
    simp only [Pi.add_apply]
    have hz := mass_bounds H.unit1 H.unit2 hx''
    rw [mem_ball,dist_zero_right] at hx''
    have hb : (‖x‖ ^ 2) ^ (k-1) ≤ 1 :=
      pow_le_one₀ (by positivity) (pow_le_one₀ (norm_nonneg _) hx''.le)
    have hp : cone k e f x ≤ 2 :=
      (mul_le_of_le_one_left hz.1 hb).trans hz.2
    have b1 := mul_le_mul_of_nonneg_left hx (by unfold edge; positivity : 0 ≤ edge k x)
    have b2 := mul_le_mul_of_nonneg_right hp (by positivity : 0 ≤ 2*(k:ℝ)*M*d x)
    unfold edge cone at *
    linarith only [b1,b2]
  rw [integral_add ir (id.const_mul _),integral_const_mul,integral_const_mul] at aux
  rw [div_mul_eq_mul_div]
  apply (le_div_iff₀ hl).mpr
  apply le_of_mul_le_mul_left _ (show 0 < 2*(k:ℝ) by positivity)
  have eqk : (k:ℝ)*(s/k) = s := mul_div_cancel₀ s hk'.ne'
  linarith only [he,aux,mul_nonneg hm hs,congrArg (fun t => 4*M*t) eqk]

end Elastic.Radial
end
