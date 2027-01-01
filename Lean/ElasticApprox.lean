import Mathlib.MeasureTheory.Function.Holder
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Tactic.Ring

open MeasureTheory Filter Topology
open scoped ENNReal
namespace Elastic.Flux
noncomputable section
variable {X : Type*} [MeasurableSpace X] {μ : Measure X}

/-- The pairing that occurs for each of the eight products in a tested
planar identity. The weights include the sign from integration by parts. -/
def term (w : Lp ℝ ∞ μ) (a b : Lp ℝ 2 μ) : ℝ := ∫ x, w x * a x * b x ∂μ

theorem term_limit (w : Lp ℝ ∞ μ) {A B : ℕ → Lp ℝ 2 μ} {a b : Lp ℝ 2 μ}
    (ha : Tendsto A atTop (𝓝 a)) (hb : Tendsto B atTop (𝓝 b)) :
    Tendsto (fun j => term w (A j) (B j)) atTop (𝓝 (term w a b)) := by
  let m := ContinuousLinearMap.mul ℝ ℝ
  let T := m.holderL μ ∞ 2 2 w
  have eq (p q : Lp ℝ 2 μ) : term w p q = inner ℝ (T p) q := by
    rw [MeasureTheory.L2.inner_def]
    apply integral_congr_ae
    filter_upwards [m.coeFn_holder (r := 2) w p] with x hx
    rw [Real.inner_apply]
    change w x * p x * q x = (m.holder 2 w p) x * q x
    rw [hx]
    rfl
  simp_rw [eq]
  have h : Tendsto (fun j => T (A j)) atTop (𝓝 (T a)) := (T.continuous.tendsto a).comp ha
  exact h.inner hb

/-- A first jet consists of a planar field and four of its partials.
We need no pointwise derivative of the limiting field. -/
structure Jet (μ : Measure X) where
  u : Lp ℝ 2 μ
  v : Lp ℝ 2 μ
  a : Lp ℝ 2 μ
  b : Lp ℝ 2 μ
  c : Lp ℝ 2 μ
  d : Lp ℝ 2 μ

structure Strong (F : ℕ → Jet μ) (f : Jet μ) : Prop where
  u : Tendsto (fun j => (F j).u) atTop (𝓝 f.u)
  v : Tendsto (fun j => (F j).v) atTop (𝓝 f.v)
  a : Tendsto (fun j => (F j).a) atTop (𝓝 f.a)
  b : Tendsto (fun j => (F j).b) atTop (𝓝 f.b)
  c : Tendsto (fun j => (F j).c) atTop (𝓝 f.c)
  d : Tendsto (fun j => (F j).d) atTop (𝓝 f.d)

/-- Integrated identity for w tr J - J w. Here F holds J and W holds w.
The two weights ρ, σ represent the entries of minus the gradient of η. -/
def Tested (η ρ σ : Lp ℝ ∞ μ) (F W : Jet μ) : Prop :=
  term η W.a F.d + term η W.d F.a - term η W.c F.b - term η W.b F.c =
    term ρ W.u F.d - term ρ W.v F.b + term σ W.v F.a - term σ W.u F.c

theorem pass {F W : ℕ → Jet μ} {f w : Jet μ} {η ρ σ : Lp ℝ ∞ μ}
    (hf : Strong F f) (hw : Strong W w) (h : ∀ j, Tested η ρ σ (F j) (W j)) :
    Tested η ρ σ f w := by
  have lhs := (((term_limit η hw.a hf.d).add
    (term_limit η hw.d hf.a)).sub (term_limit η hw.c hf.b)).sub (term_limit η hw.b hf.c)
  have rhs := (((term_limit ρ hw.u hf.d).sub
    (term_limit ρ hw.v hf.b)).add (term_limit σ hw.v hf.a)).sub (term_limit σ hw.u hf.c)
  exact tendsto_nhds_unique (lhs.congr (fun j => h j)) rhs

theorem determinant {F : ℕ → Jet μ} {f : Jet μ} {η ρ σ : Lp ℝ ∞ μ}
    (hf : Strong F f) (h : ∀ j, Tested η ρ σ (F j) (F j)) :
    2 * (term η f.a f.d - term η f.b f.c) =
      term ρ f.u f.d - term ρ f.v f.b + term σ f.v f.a - term σ f.u f.c := by
  have eq := pass hf hf h
  have swap (p q : Lp ℝ 2 μ) : term η p q = term η q p := by
    apply integral_congr_ae
    filter_upwards with x
    ring
  unfold Tested at eq
  rw [swap f.d f.a, swap f.c f.b] at eq
  rw [← eq]
  ring

theorem trace_test {F : ℕ → Jet μ} {f z : Jet μ} {η ρ σ : Lp ℝ ∞ μ}
    (hf : Strong F f) (h : ∀ j, Tested η ρ σ (F j) z)
    (ha : ∀ᵐ x ∂μ, z.a x = 1 ∧ z.b x = 0 ∧ z.c x = 0 ∧ z.d x = 1) :
    (∫ x, η x * f.d x ∂μ) + (∫ x, η x * f.a x ∂μ) =
      term ρ z.u f.d - term ρ z.v f.b + term σ z.v f.a - term σ z.u f.c := by
  have hz : Strong (fun _ => z) z := ⟨tendsto_const_nhds,tendsto_const_nhds,
    tendsto_const_nhds,tendsto_const_nhds,tendsto_const_nhds,tendsto_const_nhds⟩
  have h1 := pass hf hz h
  have ea : term η z.a f.d = (∫ x, η x * f.d x ∂μ) := by
    apply integral_congr_ae
    filter_upwards [ha] with x hx
    rw [hx.1,mul_one]
  have ed : term η z.d f.a = (∫ x, η x * f.a x ∂μ) := by
    apply integral_congr_ae
    filter_upwards [ha] with x hx
    rw [hx.2.2.2,mul_one]
  have ez (p q : Lp ℝ 2 μ) (e : ∀ᵐ x ∂μ, p x = 0) : term η p q = 0 := by
    unfold term
    rw [← integral_zero X ℝ (μ := μ)]
    apply integral_congr_ae
    filter_upwards [e] with x hx
    rw [hx,mul_zero,zero_mul]
  unfold Tested at h1
  rw [ea,ed,ez z.c f.b (ha.mono fun _ h => h.2.2.1),
    ez z.b f.c (ha.mono fun _ h => h.2.1),sub_zero,sub_zero] at h1
  exact h1

end
end Elastic.Flux
