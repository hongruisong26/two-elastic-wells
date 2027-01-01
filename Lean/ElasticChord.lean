import Mathlib.MeasureTheory.Integral.Prod
import Mathlib.Analysis.InnerProductSpace.PiL2
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Positivity
import Mathlib.Analysis.SpecialFunctions.Pow.Real

open MeasureTheory
open scoped InnerProductSpace RealInnerProductSpace

noncomputable section
namespace Elastic.Analysis

/-!
The chord computation in Lemma 3.  The law can live on any compact metric space.
Coordinates are indexed by any finite type.  All integrals are Bochner integrals.
-/
section Chord
variable {Ω ι : Type*} [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω]
  [BorelSpace Ω] [Fintype ι] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem ci {B : Type*} [MetricSpace B] [CompactSpace B] [MeasurableSpace B]
    [BorelSpace B] {ν : Measure B} [IsProbabilityMeasure ν] {f : B → ℝ}
    (h : Continuous f) : Integrable f ν :=
  h.integrable_of_hasCompactSupport (HasCompactSupport.of_compactSpace _)

def kernel (u w : ι → Ω → ℝ) (z : Ω × Ω) : ℝ :=
  ∑ i, u i z.1 * w i z.2

def energy (u : ι → Ω → ℝ) (x : Ω) : ℝ := ∑ i, u i x ^ 2

def chord (v X : ι → Ω → ℝ) (z : Ω × Ω) : ℝ :=
  ∑ i, (v i z.1 - v i z.2) * (X i z.1 - X i z.2)

omit [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] in
private theorem ckernel {u w : ι → Ω → ℝ} (hu : ∀ i, Continuous (u i))
    (hw : ∀ i, Continuous (w i)) : Continuous (kernel u w) :=
  continuous_finsetSum _ (fun i _ => ((hu i).comp continuous_fst).mul ((hw i).comp continuous_snd))

private theorem kernels {u w p q : ι → Ω → ℝ} (hu : ∀ i, Continuous (u i))
    (hw : ∀ i, Continuous (w i)) (hp : ∀ i, Continuous (p i)) (hq : ∀ i, Continuous (q i)) :
    (∫ z, kernel u w z * kernel p q z ∂μ.prod μ) =
    ∑ i, ∑ j, (∫ x, u i x * p j x ∂μ) * (∫ y, w i y * q j y ∂μ) := by
  have h (i j : ι) :
      Integrable (fun z : Ω × Ω => u i z.1 * w i z.2 * (p j z.1 * q j z.2)) (μ.prod μ) :=
    ci ((((hu i).comp continuous_fst).mul ((hw i).comp continuous_snd)).mul
      (((hp j).comp continuous_fst).mul ((hq j).comp continuous_snd)))
  simp only [kernel, Finset.sum_mul]
  simp only [Finset.mul_sum]
  rw [integral_finsetSum _ (fun i _ => integrable_finsetSum _ (fun j _ => h i j))]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ (fun j _ => h i j)]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← integral_prod_mul (fun x => u i x * p j x) (fun x => w i x * q j x)]
  apply integral_congr_ae
  filter_upwards with z
  ring

private theorem diag_zero {u w : ι → Ω → ℝ} {s : Ω → ℝ}
    (hu : ∀ i, Continuous (u i)) (hw : ∀ i, Continuous (w i)) (hs : Continuous s)
    (mu : ∀ i, (∫ x, u i x ∂μ) = 0) (mw : ∀ i, (∫ x, w i x ∂μ) = 0) :
    (∫ z : Ω × Ω, (s z.1 + s z.2) * kernel u w z ∂μ.prod μ) = 0 := by
  have h (i : ι) := ((hu i).comp (continuous_fst (Y := Ω))).mul
    ((hw i).comp (continuous_snd (X := Ω)))
  simp only [kernel, Finset.mul_sum]
  rw [integral_finsetSum]
  case hf =>
    intro i _
    exact ci (((hs.comp continuous_fst).add (hs.comp continuous_snd)).mul (h i))
  refine Finset.sum_eq_zero fun i _ => ?_
  have e (z : Ω × Ω) : (s z.1 + s z.2) * (u i z.1 * w i z.2) =
      (s z.1 * u i z.1) * w i z.2 + u i z.1 * (s z.2 * w i z.2) := by ring
  simp only [e]
  rw [integral_add, integral_prod_mul (fun x => s x * u i x) (w i),
      integral_prod_mul (u i) (fun y => s y * w i y), mu i, mw i]
  · ring
  · exact ci (((hs.mul (hu i)).comp continuous_fst).mul ((hw i).comp continuous_snd))
  · exact ci (((hu i).comp continuous_fst).mul ((hs.mul (hw i)).comp continuous_snd))

/-- The same-point term is retained so that the identity holds with equality.
    The last term is tr(N²), with no assumption about its sign. -/
theorem chord_identity [DecidableEq ι] {v X : ι → Ω → ℝ}
    (hv : ∀ i, Continuous (v i)) (hx : ∀ i, Continuous (X i))
    (mv : ∀ i, (∫ x, v i x ∂μ) = 0) (mx : ∀ i, (∫ x, X i x ∂μ) = 0)
    {a : ℝ} (iso : ∀ i j, (∫ x, X i x * X j x ∂μ) = if i = j then a else 0) :
    (∫ z, chord v X z ^ 2 ∂μ.prod μ) =
      (∫ z : Ω × Ω, ((∑ i, v i z.1 * X i z.1) + (∑ i, v i z.2 * X i z.2)) ^ 2 ∂μ.prod μ)
      + 2 * a * (∫ x, energy v x ∂μ)
      + 2 * ∑ i, ∑ j, (∫ x, v i x * X j x ∂μ) * (∫ x, v j x * X i x ∂μ) := by
  let s := fun x => ∑ i, v i x * X i x
  let d := fun z : Ω × Ω => s z.1 + s z.2
  let b := kernel v X
  let c := kernel X v
  have hs : Continuous s := continuous_finsetSum _ fun i _ => (hv i).mul (hx i)
  have hd : Continuous d := (hs.comp continuous_fst).add (hs.comp continuous_snd)
  have hb : Continuous b := ckernel hv hx
  have hc : Continuous c := ckernel hx hv
  have db : (∫ z, d z * b z ∂μ.prod μ) = 0 := diag_zero hv hx hs mv mx
  have dc : (∫ z, d z * c z ∂μ.prod μ) = 0 := diag_zero hx hv hs mx mv
  have bb : (∫ z, b z * b z ∂μ.prod μ) = a * ∫ x, energy v x ∂μ := by
    unfold b energy
    rw [kernels hv hx hv hx, integral_finsetSum]
    · simp [iso, mul_ite, sq, Finset.sum_mul, mul_comm a]
    · intro i _
      exact ci ((hv i).pow 2)
  have cc : (∫ z, c z * c z ∂μ.prod μ) = a * ∫ x, energy v x ∂μ := by
    unfold c energy
    rw [kernels hx hv hx hv, integral_finsetSum]
    · simp [iso, ite_mul, sq, Finset.mul_sum]
    · intro i _
      exact ci ((hv i).pow 2)
  have bc : (∫ z, b z * c z ∂μ.prod μ) =
      ∑ i, ∑ j, (∫ x, v i x * X j x ∂μ) * (∫ x, v j x * X i x ∂μ) := by
    unfold b c
    rw [kernels hv hx hx hv]
    simp only [mul_comm (X _ _) (v _ _)]
  have e (z : Ω × Ω) : chord v X z ^ 2 =
      d z ^ 2 + b z * b z + c z * c z + 2 * (b z * c z) -
      2 * (d z * b z) - 2 * (d z * c z) := by
    have hz : chord v X z = d z - b z - c z := by
      simp only [chord, d, b, c, s, kernel, ← Finset.sum_add_distrib, ← Finset.sum_sub_distrib]
      exact Finset.sum_congr rfl fun i _ => by ring
    rw [hz]
    ring
  have i₁ : Integrable (fun z => d z ^ 2) (μ.prod μ) := ci (hd.pow 2)
  have i₂ : Integrable (fun z => b z * b z) (μ.prod μ) := ci (hb.mul hb)
  have i₃ : Integrable (fun z => c z * c z) (μ.prod μ) := ci (hc.mul hc)
  have i₄ : Integrable (fun z => 2 * (b z * c z)) (μ.prod μ) :=
    ci (continuous_const.mul (hb.mul hc))
  have i₅ : Integrable (fun z => 2 * (d z * b z)) (μ.prod μ) :=
    ci (continuous_const.mul (hd.mul hb))
  have i₆ : Integrable (fun z => 2 * (d z * c z)) (μ.prod μ) :=
    ci (continuous_const.mul (hd.mul hc))
  simp only [e]
  rw [integral_sub, integral_sub, integral_add, integral_add, integral_add]
  all_goals try first
    | exact i₁
    | exact i₂
    | exact i₃
    | exact i₄
    | exact i₅
    | exact i₆
    | exact i₁.add i₂
    | exact (i₁.add i₂).add i₃
    | exact ((i₁.add i₂).add i₃).add i₄
    | exact (((i₁.add i₂).add i₃).add i₄).sub i₅
  simp only [integral_const_mul, db, dc, bb, cc, bc]
  unfold d s
  ring

/-- The symmetric cross-covariance is exactly what rules out infinitesimal rotations. -/
theorem chord_coercive [DecidableEq ι] {v X : ι → Ω → ℝ}
    (hv : ∀ i, Continuous (v i)) (hx : ∀ i, Continuous (X i))
    (mv : ∀ i, (∫ x, v i x ∂μ) = 0) (mx : ∀ i, (∫ x, X i x ∂μ) = 0)
    {a : ℝ} (iso : ∀ i j, (∫ x, X i x * X j x ∂μ) = if i = j then a else 0)
    (symm : ∀ i j, (∫ x, v i x * X j x ∂μ) = ∫ x, v j x * X i x ∂μ) :
    2 * a * (∫ x, energy v x ∂μ) ≤ ∫ z, chord v X z ^ 2 ∂μ.prod μ := by
  rw [chord_identity hv hx mv mx iso]
  apply le_add_of_le_of_nonneg
  · exact le_add_of_nonneg_left (integral_nonneg fun _ => sq_nonneg _)
  · apply mul_nonneg (by norm_num)
    refine Finset.sum_nonneg fun i _ => Finset.sum_nonneg fun j _ => ?_
    rw [symm i j]
    exact mul_self_nonneg _

/- Real Cauchy-Schwarz supplies the factor four using only the two uniform bounds. -/
omit [MetricSpace Ω] [CompactSpace Ω] [MeasurableSpace Ω] [BorelSpace Ω] in
theorem chord_bound {v X : ι → Ω → ℝ} {M : ℝ} (hM : 0 ≤ M)
    (hv : ∀ x, energy v x ≤ M ^ 2) (hx : ∀ x, energy X x ≤ 1) (z : Ω × Ω) :
    |chord v X z| ≤ 4 * M := by
  let V : Ω → EuclideanSpace ℝ ι := fun x => WithLp.toLp 2 (fun i => v i x)
  let Y : Ω → EuclideanSpace ℝ ι := fun x => WithLp.toLp 2 (fun i => X i x)
  have hV (x) : ‖V x‖ ≤ M := by
    have he : ‖V x‖ ^ 2 ≤ M ^ 2 := by
      simpa [V, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, energy] using hv x
    nlinarith
  have hY (x) : ‖Y x‖ ≤ 1 := by
    have he : ‖Y x‖ ^ 2 ≤ 1 := by
      simpa [Y, EuclideanSpace.norm_sq_eq, Real.norm_eq_abs, energy] using hx x
    nlinarith
  have eq : chord v X z = ⟪V z.1 - V z.2, Y z.1 - Y z.2⟫ := by
    simp [chord, PiLp.inner_apply, V, Y, mul_comm]
  rw [eq]
  refine (abs_real_inner_le_norm _ _).trans ?_
  calc
    _ ≤ (M + M) * (1 + 1) :=
      mul_le_mul ((norm_sub_le _ _).trans (add_le_add (hV _) (hV _)))
        ((norm_sub_le _ _).trans (add_le_add (hY _) (hY _))) (norm_nonneg _) (by positivity)
    _ = _ := by ring

/-- Mean absolute projected difference controls the displacement variance. -/
theorem chord_L1 [DecidableEq ι] {v X : ι → Ω → ℝ}
    (hv : ∀ i, Continuous (v i)) (hx : ∀ i, Continuous (X i))
    (mv : ∀ i, (∫ x, v i x ∂μ) = 0) (mx : ∀ i, (∫ x, X i x ∂μ) = 0)
    {a : ℝ} (iso : ∀ i j, (∫ x, X i x * X j x ∂μ) = if i = j then a else 0)
    (symm : ∀ i j, (∫ x, v i x * X j x ∂μ) = ∫ x, v j x * X i x ∂μ)
    {M : ℝ} (hM : 0 ≤ M) (bv : ∀ x, energy v x ≤ M ^ 2) (bx : ∀ x, energy X x ≤ 1) :
    2 * a * (∫ x, energy v x ∂μ) ≤ 4 * M * ∫ z, |chord v X z| ∂μ.prod μ := by
  have hz : Continuous (chord v X) :=
    continuous_finsetSum _ fun i _ =>
      (((hv i).comp continuous_fst).sub ((hv i).comp continuous_snd)).mul
        (((hx i).comp continuous_fst).sub ((hx i).comp continuous_snd))
  refine (chord_coercive hv hx mv mx iso symm).trans ?_
  rw [← integral_const_mul]
  apply integral_mono
  · exact ci (hz.pow 2)
  · exact ci (continuous_const.mul hz.abs)
  · intro z
    change chord v X z ^ 2 ≤ 4 * M * |chord v X z|
    rw [← sq_abs, sq]
    exact mul_le_mul_of_nonneg_right (chord_bound hM bv bx z) (abs_nonneg _)

end Chord

/-- Combining concentration near a maximum with the chord estimate.
    This includes the degenerate case of zero maximum or zero error. -/
theorem exponent_gain (n : ℕ) {M c C err E : ℝ} (hM : 0 ≤ M)
    (hc : 0 < c) (hC : 0 ≤ C) (herr : 0 ≤ err)
    (mass : c * M ^ (n+2) ≤ E) (upper : E ≤ C * M * err) :
    E ≤ C * (C / c) ^ (1 / ((n : ℝ) + 1)) * err ^ (1 + 1 / ((n : ℝ) + 1) : ℝ) := by
  have hm : M ^ (n+1) ≤ (C / c) * err := by
    rcases hM.eq_or_lt with e | h
    · subst M
      simp only [zero_pow (Nat.succ_ne_zero n)]
      positivity
    apply (mul_le_mul_iff_right₀ (mul_pos hc h)).mp
    calc
      _ = c * M ^ (n+2) := by rw [pow_succ M (n+1)]; ring
      _ ≤ C * M * err := mass.trans upper
      _ = _ := by field_simp
  have hn : 0 ≤ 1 / ((n : ℝ) + 1) := by positivity
  have h := Real.rpow_le_rpow (pow_nonneg hM _) hm hn
  rw [Real.mul_rpow (by positivity) herr] at h
  have he : (M ^ (n+1)) ^ (1 / ((n : ℝ) + 1)) = M := by
    simpa using Real.pow_rpow_inv_natCast hM (Nat.succ_ne_zero n)
  rw [he] at h
  rw [Real.rpow_add_of_nonneg herr (by norm_num) hn, Real.rpow_one]
  exact upper.trans ((mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left h hC) herr).trans_eq
    (by ring))

end Elastic.Analysis
