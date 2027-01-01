import ElasticChangeMeasure
import ElasticApproxOn
import ElasticRankCompact
import ElasticSelect
import Mathlib.Analysis.Calculus.FDeriv.Comp
import Mathlib.Analysis.Calculus.FDeriv.Linear

/-! Strong approximation and L¹ control under a linear change of variables. -/
noncomputable section
namespace Elastic.Change
open MeasureTheory Measure Filter Set Metric Elastic.Good Elastic.Rank
open scoped ENNReal Topology

variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E]
local notation "EndE" => E →L[ℝ] E
variable {U V : Set E}

/-- The spatial substitution acts on the right of a gradient. -/
def transform (A : E ≃L[ℝ] E) (G : E → EndE) (y : E) : EndE :=
  (G (A.symm y)).comp A.symm.toContinuousLinearMap

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem transform_inverse (A : E ≃L[ℝ] E) (G : E → EndE) (x : E) :
    (transform A G (A x)).comp A.toContinuousLinearMap = G x := by
  ext u
  change G (A.symm (A x)) (A.symm (A u)) = G x u
  rw [A.symm_apply_apply, A.symm_apply_apply]

theorem integrable_transform (A : E ≃L[ℝ] E) {G : E → EndE}
    (hg : IntegrableOn G U) (sub : V ⊆ A '' U) :
    IntegrableOn (transform A G) V := by
  let T : (EndE) →L[ℝ] (EndE) := A.symm.toContinuousLinearMap.precomp E
  exact T.integrable_comp (((integrable_image A U G).mpr hg).mono_set sub)

/-- Uniform integral comparison on a subset of the transformed set. -/
theorem bound (A : E ≃L[ℝ] E) (sub : V ⊆ A '' U)
    {u v : E → ℝ} {C : ℝ} (hu : IntegrableOn u U) (hn : ∀ y, 0 ≤ v y)
    (hb : ∀ y, v y ≤ C * u (A.symm y)) (hp : ∀ x, 0 ≤ u x) (hc : 0 ≤ C) :
    (∫ y in V, v y) ≤ (C * jac A) * (∫ x in U, u x) := by
  have hi : IntegrableOn (fun y => C * u (A.symm y)) (A '' U) :=
    ((integrable_image A U u).mpr hu).const_mul C
  calc
    _ ≤ ∫ y in V, C * u (A.symm y) :=
      integral_mono_of_nonneg (Eventually.of_forall hn) (hi.mono_set sub)
        (Eventually.of_forall hb)
    _ ≤ ∫ y in A '' U, C * u (A.symm y) :=
      setIntegral_mono_set hi (Eventually.of_forall fun _ => mul_nonneg hc (hp _))
        (Eventually.of_forall fun _ hx => sub hx)
    _ = _ := by rw [integral_const_mul,integral_image A U u,smul_eq_mul,mul_assoc]

theorem zero_of_bound (A : E ≃L[ℝ] E) (sub : V ⊆ A '' U)
    {u v : ℕ → E → ℝ} {C : ℝ} (hu : ∀ j, IntegrableOn (u j) U)
    (hn : ∀ j y, 0 ≤ v j y) (hb : ∀ j y, v j y ≤ C * u j (A.symm y))
    (hp : ∀ j x, 0 ≤ u j x) (hc : 0 ≤ C)
    (ht : Tendsto (fun j => ∫ x in U, u j x) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ y in V, v j y) atTop (𝓝 0) := by
  have htop := ht.const_mul (C * jac A)
  rw [mul_zero] at htop
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds htop
    (fun j => integral_nonneg (hn j))
    (fun j => bound A sub (hu j) (hn j) (hb j) (hp j) hc)

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem norm_comp_sub_le (F H D : EndE) :
    ‖F.comp D - H.comp D‖ ≤ ‖D‖ * ‖F - H‖ := by
  rw [← ContinuousLinearMap.sub_comp,mul_comm]
  exact ContinuousLinearMap.opNorm_comp_le _ _

/-- Any subdomain of the image inherits actual approximating maps with
their Fréchet derivatives and both strong L¹ limits. -/
theorem transport (A : E ≃L[ℝ] E) {f : E → E} {G : E → EndE}
    (hu : Bornology.IsBounded U) (hf : IntegrableOn f U) (hg : IntegrableOn G U)
    (a : ApproxOn volume U f G) (sub : V ⊆ A '' U) :
    IntegrableOn (fun y => f (A.symm y)) V ∧ IntegrableOn (transform A G) V ∧
    Nonempty (ApproxOn volume V (fun y => f (A.symm y)) (transform A G)) := by
  refine ⟨((integrable_image A U f).mpr hf).mono_set sub,
    integrable_transform A hg sub,⟨{
      k := fun j y => a.k j (A.symm y)
      D := fun j => transform A (a.D j)
      ck := fun j => (a.ck j).comp A.symm.continuous
      cD := fun j => (A.symm.toContinuousLinearMap.precomp E).continuous.comp
        ((a.cD j).comp A.symm.continuous)
      hd := ?_
      tk := ?_
      tD := ?_
    }⟩⟩
  · intro j y hy
    have hy' : A.symm y ∈ U := by
      rw [A.image_eq_preimage_symm] at sub
      exact sub hy
    exact (a.hd j _ hy').comp y A.symm.hasFDerivAt
  · have hi (j : ℕ) : IntegrableOn (a.k j) U :=
      ((a.ck j).continuousOn.integrableOn_compact hu.isCompact_closure).mono_set subset_closure
    exact zero_of_bound A sub (C := 1) (u := fun j x => ‖f x - a.k j x‖)
      (fun j => (hf.sub (hi j)).norm) (fun _ _ => norm_nonneg _)
      (fun _ _ => by rw [one_mul]) (fun _ _ => norm_nonneg _) zero_le_one a.tk
  · have hi (j : ℕ) : IntegrableOn (a.D j) U :=
      ((a.cD j).continuousOn.integrableOn_compact hu.isCompact_closure).mono_set subset_closure
    exact zero_of_bound A sub (C := ‖A.symm.toContinuousLinearMap‖)
      (u := fun j x => ‖G x - a.D j x‖)
      (fun j => (hg.sub (hi j)).norm) (fun _ _ => norm_nonneg _)
      (fun _ _ => norm_comp_sub_le _ _ _) (fun _ _ => norm_nonneg _) (norm_nonneg _) a.tD

/-- L¹ rigidity in transformed coordinates gives rigidity on the exact
preimage, with the rotation composed on the right by A. -/
theorem pullback_l1 (A : E ≃L[ℝ] E) {G : ℕ → E → EndE}
    (hv : Bornology.IsBounded V) (hg : ∀ j, IntegrableOn (transform A (G j)) V)
    (Q : EndE) (hlim : Tendsto (fun j => ∫ y in V, ‖transform A (G j) y - Q‖)
      atTop (𝓝 0)) :
    Tendsto (fun j => ∫ x in A ⁻¹' V, ‖G j x - Q.comp A.toContinuousLinearMap‖)
      atTop (𝓝 0) := by
  have sub : A ⁻¹' V ⊆ A.symm '' V := by rw [A.symm.image_eq_preimage_symm]; exact Subset.rfl
  have hi : IntegrableOn (fun _ : E => Q) V := integrableOn_const hv.measure_lt_top.ne
  refine zero_of_bound A.symm sub (C := ‖A.toContinuousLinearMap‖)
    (u := fun j y => ‖transform A (G j) y - Q‖)
    (fun j => ((hg j).sub hi).norm) (fun _ _ => norm_nonneg _) ?_
    (fun _ _ => norm_nonneg _) (norm_nonneg _) hlim
  intro j x
  have h := norm_comp_sub_le (transform A (G j) (A x)) Q A.toContinuousLinearMap
  rw [transform_inverse] at h
  exact h

variable {S T : Set (E →L[ℝ] E)}

omit [MeasurableSpace E] [BorelSpace E] [FiniteDimensional ℝ E] in
theorem dist_right_le (D : EndE) (hS : S.Nonempty)
    (hST : ∀ R ∈ S, R.comp D ∈ T) (F : EndE) :
    infDist (F.comp D) T ≤ (‖D‖ + 1) * infDist F S := by
  have hp : 0 < ‖D‖ + 1 := add_pos_of_nonneg_of_pos (norm_nonneg _) zero_lt_one
  rw [mul_comm,← div_le_iff₀ hp,le_infDist hS]
  intro R hR
  rw [div_le_iff₀ hp]
  apply (infDist_le_dist_of_mem (hST R hR)).trans
  rw [dist_eq_norm,dist_eq_norm,mul_comm]
  exact (norm_comp_sub_le _ _ _).trans
    (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one) (norm_nonneg _))

/-- No compactness is needed for the two sets. One-sided inclusion of the
right-transformed source set in the target suffices. -/
theorem forward_bound (A : E ≃L[ℝ] E) {G : E → EndE}
    (hu : Bornology.IsBounded U) (hg : IntegrableOn G U) (hS : S.Nonempty)
    (hST : ∀ R ∈ S, R.comp A.symm.toContinuousLinearMap ∈ T) (sub : V ⊆ A '' U) :
    (∫ y in V, infDist (transform A G y) T) ≤
      ((‖A.symm.toContinuousLinearMap‖ + 1) * jac A) * (∫ x in U, infDist (G x) S) := by
  have : IsFiniteMeasure (volume.restrict U) := isFiniteMeasure_restrict.mpr hu.measure_lt_top.ne
  exact bound A sub (u := fun x => infDist (G x) S)
    (Elastic.Bridge.distance_integrable hg hS) (fun _ => infDist_nonneg)
    (fun _ => dist_right_le _ hS hST _) (fun _ => infDist_nonneg) (by positivity)

theorem forward_dist (A : E ≃L[ℝ] E) {G : ℕ → E → EndE}
    (hu : Bornology.IsBounded U) (hg : ∀ j, IntegrableOn (G j) U) (hS : S.Nonempty)
    (hST : ∀ R ∈ S, R.comp A.symm.toContinuousLinearMap ∈ T) (sub : V ⊆ A '' U)
    (hlim : Tendsto (fun j => ∫ x in U, infDist (G j x) S) atTop (𝓝 0)) :
    Tendsto (fun j => ∫ y in V, infDist (transform A (G j) y) T) atTop (𝓝 0) := by
  have ht := hlim.const_mul ((‖A.symm.toContinuousLinearMap‖ + 1) * jac A)
  rw [mul_zero] at ht
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht
    (fun _ => integral_nonneg fun _ => infDist_nonneg)
    (fun j => forward_bound A hu (hg j) hS hST sub)

omit [MeasurableSpace E] [BorelSpace E] in
theorem orbit_to_SO (A : E ≃L[ℝ] E) :
    ∀ R ∈ orbit A.toLinearEquiv.toLinearMap, R.comp A.symm.toContinuousLinearMap ∈ SO E := by
  rintro _ ⟨Q,hQ,rfl⟩
  have he :
      (Q.comp A.toLinearEquiv.toLinearMap.toContinuousLinearMap).comp
        A.symm.toContinuousLinearMap = Q := by
    ext x
    change Q (A (A.symm x)) = Q x
    rw [A.apply_symm_apply]
  exact he.symm ▸ hQ

theorem forward_orbit (A : E ≃L[ℝ] E) {G : ℕ → E → EndE}
    (hu : Bornology.IsBounded U) (hg : ∀ j, IntegrableOn (G j) U) (sub : V ⊆ A '' U)
    (hlim : Tendsto (fun j => ∫ x in U, infDist (G j x) (orbit A.toLinearEquiv.toLinearMap))
      atTop (𝓝 0)) :
    Tendsto (fun j => ∫ y in V, infDist (transform A (G j) y) (SO E)) atTop (𝓝 0) :=
  forward_dist A hu hg (nonempty_orbit _) (orbit_to_SO A) sub hlim

end Elastic.Change
