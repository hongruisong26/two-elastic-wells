import ElasticSix
import ElasticSign
import Mathlib.MeasureTheory.Function.L2Space

open MeasureTheory Metric Filter Set Topology Elastic.Rank
open scoped RealInnerProductSpace NNReal ENNReal
noncomputable section
namespace Elastic.Radial
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]

def coord (Q : E →L[ℝ] E) (y : E → E) (e x : E) : ℝ :=
  ⟪e,x⟫ - ⟪Q e,y x⟫

variable {Q : E →L[ℝ] E} {y : E → E} {e f : E}

theorem coord_lip {K : ℝ≥0} (hy : LipschitzWith K y) (Q : E →L[ℝ] E) (e : E) :
    ∃ L, LipschitzWith L (coord Q y e) := by
  exact ⟨_, (innerSL ℝ e).lipschitzWith.sub ((innerSL ℝ (Q e)).lipschitzWith.comp hy)⟩

theorem coord_deriv {x : E} (hy : DifferentiableAt ℝ y x) (Q : E →L[ℝ] E) (e v : E) :
    fderiv ℝ (coord Q y e) x v = ⟪e,v⟫ - ⟪Q e, fderiv ℝ y x v⟫ := by
  have h := (innerSL ℝ e).hasFDerivAt.sub
    ((innerSL ℝ (Q e)).hasFDerivAt.comp x hy.hasFDerivAt)
  exact DFunLike.congr_fun h.fderiv v

theorem orth (hq : Q ∈ SO E) (e v : E) : ⟪Q e,Q v⟫ = ⟪e,v⟫ := by
  let q : E →ₗᵢ[ℝ] E := ⟨Q.toLinearMap,hq.2⟩
  exact q.inner_map_map e v

theorem coord_bound (hq : Q ∈ SO E) (he : ‖e‖ = 1) (y : E → E) (x : E) :
    |coord Q y e x| ≤ ‖Q x-y x‖ := by
  rw [coord,← orth hq e x,← inner_sub_right]
  simpa only [hq.2,he,one_mul] using abs_real_inner_le_norm (Q e) (Q x-y x)

theorem component_bound (hq : Q ∈ SO E) {x : E} (hx : DifferentiableAt ℝ y x)
    (he : ‖e‖ = 1) (hf : ‖f‖ = 1) :
    |fderiv ℝ (coord Q y e) x f| ≤ ‖Q - fderiv ℝ y x‖ := by
  rw [coord_deriv hx,← orth hq e f,← inner_sub_right]
  refine (abs_real_inner_le_norm _ _).trans ?_
  rw [hq.2,he,one_mul]
  simpa only [hf,mul_one,sub_apply] using (Q - fderiv ℝ y x).le_opNorm f

theorem spin_bound (hq : Q ∈ SO E) {x : E} (hx : DifferentiableAt ℝ y x)
    (he : ‖e‖ = 1) (hf : ‖f‖ = 1) (hx' : ‖x‖ ≤ 1) :
    |spin (coord Q y f) e f x| ≤ 2 * ‖Q - fderiv ℝ y x‖ := by
  unfold spin
  refine (abs_sub _ _).trans ?_
  rw [abs_mul,abs_mul,two_mul]
  have h (w : E) (hw : ‖w‖ = 1) : |⟪x,w⟫| ≤ 1 := by
    exact (abs_real_inner_le_norm _ _).trans (by rwa [hw,mul_one])
  exact add_le_add
    ((mul_le_of_le_one_left (abs_nonneg _) (h e he)).trans (component_bound hq hx hf hf))
    ((mul_le_of_le_one_left (abs_nonneg _) (h f hf)).trans (component_bound hq hx hf he))

def diagErr (Q : E →L[ℝ] E) (y : E → E) (e x : E) := |1 - ⟪Q e, fderiv ℝ y x e⟫|

theorem diag_eq (Q : E →L[ℝ] E) {x : E} (hx : DifferentiableAt ℝ y x)
    (he : ‖e‖ = 1) :
    |fderiv ℝ (coord Q y e) x e| = diagErr Q y e x := by
  rw [coord_deriv hx,real_inner_self_eq_norm_sq,he,one_pow,diagErr]

variable [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
  {μ : Measure E} [Measure.IsAddHaarMeasure μ]
  {χ d : E → ℝ} {K : Set (E →L[ℝ] E)} {τ M s γ L : ℝ}
local notation "B" => ball (0:E) 1

/-- The inputs taken from the single-well step. The field y has
already been centred; the same Q is used for every plane. -/
structure Energy (μ : Measure E) (y : E → E) (Q : E →L[ℝ] E) (M s γ : ℝ) : Prop where
  hq : Q ∈ SO E
  iy : IntegrableOn (fun x => ‖Q x-y x‖^2) B μ
  ig : IntegrableOn (fun x => ‖Q - fderiv ℝ y x‖^2) B μ
  displacement : (∫ x in B, ‖Q x-y x‖^2 ∂μ) ≤ M*s^(1+2*γ)
  gradient : 4*(∫ x in B, ‖Q - fderiv ℝ y x‖^2 ∂μ) ≤ M*s
  sym : ∀ e : E, ‖e‖ = 1 → IntegrableOn (diagErr Q y e) B μ ∧
    (∫ x in B, diagErr Q y e x ∂μ) ≤ M*s/2

/-- No norm-dependent convention on ties is needed here. A nearest
point may be supplied in any norm that dominates the operator norm. -/
def Assigned (K : Set (E →L[ℝ] E)) (F : E →L[ℝ] E) (χ d L : ℝ) : Prop :=
  ‖F‖ ≤ L ∧ ∃ A : E →L[ℝ] E, ((A ∈ SO E ∧ χ = 0) ∨ (A ∈ K ∧ χ = 1)) ∧
    ‖F-A‖ ≤ d ∧ ‖A‖ ≤ L

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem projected_signs (good : Elastic.Frame.Good K τ (e,f)) (ht : 0 < τ)
    (ht1 : τ ≤ 1) (hq : Q ∈ SO E) (hM : 4*(1+L) ≤ M)
    {x : E} (hx : DifferentiableAt ℝ y x)
    (ha : Assigned K (fderiv ℝ y x) (χ x) (d x) L) :
    τ^2 * χ x - M*d x ≤ det (coord Q y e) (coord Q y f) e f x ∧
    mass e f x * (τ^2 * χ x - M*d x) ≤ tangent (coord Q y e) (coord Q y f) e f x := by
  obtain ⟨hF,A,phase,hd,hA⟩ := ha
  have h := Elastic.Sign.bounds_mono good ht ht1 hq phase hd hF hA hM ⟪x,e⟫ ⟪x,f⟫
  obtain ⟨he,hf,ho,_⟩ := good
  change ‖e‖ = 1 at he
  change ‖f‖ = 1 at hf
  change ⟪e,f⟫ = 0 at ho
  have ho' : ⟪f,e⟫ = 0 := (real_inner_comm _ _).trans ho
  simp only [mass, tangent,det,coord_deriv hx,real_inner_self_eq_norm_sq,he,hf,one_pow,
    ho,ho',zero_sub]
  exact h

theorem Energy.project (H : Energy μ y Q M s γ)
    (good : Elastic.Frame.Good K τ (e,f)) (ht : 0 < τ) (ht1 : τ ≤ 1)
    (hM : 4*(1+L) ≤ M) {C : ℝ≥0} (hy : LipschitzWith C y)
    (ha : ∀ᵐ x ∂μ.restrict B, Assigned K (fderiv ℝ y x) (χ x) (d x) L) :
    Control μ χ d (coord Q y e) (coord Q y f) e f (τ^2) M s γ := by
  have he : ‖e‖ = 1 := good.1
  have hf : ‖f‖ = 1 := good.2.1
  have dy : ∀ᵐ x ∂μ.restrict B, DifferentiableAt ℝ y x :=
    ae_restrict_of_ae hy.ae_differentiableAt
  obtain ⟨K₁,hu⟩ := coord_lip hy Q e
  obtain ⟨K₂,hv⟩ := coord_lip hy Q f
  have domb : ∀ᵐ x ∂μ.restrict B, coord Q y e x ^ 2 ≤ ‖Q x - y x‖^2 := by
    filter_upwards with x
    rw [← sq_abs]
    exact pow_le_pow_left₀ (abs_nonneg _) (coord_bound H.hq he y x) 2
  have hi : IntegrableOn (fun x => coord Q y e x ^ 2) B μ :=
    Integrable.mono_nonneg H.iy (hu.continuous.pow 2).aestronglyMeasurable
      (Eventually.of_forall (fun _ => sq_nonneg _)) domb
  have gs : Measurable (spin (coord Q y f) e f) := by
    unfold spin
    fun_prop
  have bound : ∀ᵐ x ∂μ.restrict B, spin (coord Q y f) e f x ^ 2 ≤
      4*‖Q - fderiv ℝ y x‖^2 := by
    filter_upwards [dy,ae_restrict_mem measurableSet_ball] with x hx hx'
    rw [mem_ball,dist_zero_right] at hx'
    rw [← sq_abs]
    exact (pow_le_pow_left₀ (abs_nonneg _) (spin_bound H.hq hx he hf hx'.le) 2).trans_eq (by ring)
  have gi : IntegrableOn (fun x => spin (coord Q y f) e f x ^ 2) B μ :=
    (H.ig.const_mul 4).mono_nonneg (gs.pow_const 2).aestronglyMeasurable
      (Eventually.of_forall (fun _ => sq_nonneg _)) bound
  have sgn := (dy.and ha).mono fun x h => projected_signs good ht ht1 H.hq hM h.1 h.2
  have tbound : ∀ᵐ x ∂μ.restrict B, |tr (coord Q y e) (coord Q y f) e f x| ≤
      diagErr Q y e x + diagErr Q y f x := by
    filter_upwards [dy] with x hx
    unfold tr
    rw [← diag_eq Q hx he,← diag_eq Q hx hf]
    exact abs_add_le _ _
  obtain ⟨t1,b1⟩ := H.sym e he
  obtain ⟨t2,b2⟩ := H.sym f hf
  have it : IntegrableOn (tr (coord Q y e) (coord Q y f) e f) B μ := by
    refine (t1.add t2).mono' ?_ ?_
    · exact ((measurable_fderiv_apply_const ℝ _ _).add
        (measurable_fderiv_apply_const ℝ _ _)).aestronglyMeasurable
    · simpa only [Real.norm_eq_abs,Pi.add_apply] using tbound
  refine ⟨⟨K₁,K₂,hu,hv⟩,he,hf,good.2.2.1,sgn.mono (fun _ h => h.1),sgn.mono (fun _ h => h.2),
    (memLp_two_iff_integrable_sq hu.continuous.aestronglyMeasurable).mpr hi,
    (memLp_two_iff_integrable_sq gs.aestronglyMeasurable).mpr gi,
    (integral_mono_ae hi H.iy domb).trans H.displacement,?_,it,?_⟩
  · refine le_trans (integral_mono_ae gi (H.ig.const_mul 4) bound) ?_
    rw [integral_const_mul]
    exact H.gradient
  · refine (integral_mono_ae it.abs (t1.add t2) tbound).trans ?_
    simp only [Pi.add_apply,integral_add t1 t2]
    linarith only [b1,b2]

end Elastic.Radial
end
