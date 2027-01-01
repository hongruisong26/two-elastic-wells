import ElasticRankContract

/-! The compact orbit and the simultaneous gap required in the small-phase lemma.
Orbit sets use the operator-norm topology on continuous endomorphisms. -/
noncomputable section
namespace Elastic.Rank
open Module Submodule
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]

def SO (E : Type*) [NormedAddCommGroup E] [InnerProductSpace ℝ E] : Set (E →L[ℝ] E) :=
  {R | R.det = 1 ∧ ∀ x : E, ‖R x‖ = ‖x‖}

theorem compact_SO : IsCompact (SO E) := by
  have hd : IsClosed {R : E →L[ℝ] E | R.det = 1} :=
    isClosed_eq ContinuousLinearMap.continuous_det continuous_const
  have hn : IsClosed {R : E →L[ℝ] E | ∀ x : E, ‖R x‖ = ‖x‖} := by
    rw [Set.ofPred_forall]
    apply isClosed_iInter
    intro x
    exact isClosed_eq (by fun_prop) continuous_const
  have hc : IsClosed (SO E) := hd.inter hn
  apply (isCompact_closedBall (0 : E →L[ℝ] E) 1).of_isClosed_subset hc
  intro R hR
  rw [Metric.mem_closedBall, dist_zero_right]
  apply R.opNorm_le_bound zero_le_one
  intro x
  rw [hR.2, one_mul]

def orbit (H : E →ₗ[ℝ] E) : Set (E →L[ℝ] E) :=
  (fun R : E →L[ℝ] E => R.comp H.toContinuousLinearMap) '' SO E

theorem compact_orbit (H : E →ₗ[ℝ] E) : IsCompact (orbit H) :=
  compact_SO.image (by fun_prop)

theorem nonempty_orbit (H : E →ₗ[ℝ] E) : (orbit H).Nonempty := by
  have hr : ContinuousLinearMap.id ℝ E ∈ SO E := by
    constructor
    · change LinearMap.det (LinearMap.id : E →ₗ[ℝ] E) = 1
      simp
    · exact fun x => rfl
  exact ⟨_, Set.mem_image_of_mem _ hr⟩

theorem mem_orbit (H : E →ₗ[ℝ] E) (F : E →L[ℝ] E) :
    F ∈ orbit H ↔ ∃ R : E ≃ₗᵢ[ℝ] E, IsProper R ∧ ∀ x : E, F x = R (H x) := by
  constructor
  · rintro ⟨R,hR,rfl⟩
    let L : E →ₗᵢ[ℝ] E := ⟨R.toLinearMap,hR.2⟩
    exact ⟨L.toLinearIsometryEquiv rfl, hR.1, fun x => rfl⟩
  · rintro ⟨R,hR,hF⟩
    refine ⟨R.toLinearMap.toContinuousLinearMap, ⟨hR, R.norm_map⟩, ?_⟩
    ext x
    exact (hF x).symm

def SmallPhaseHypothesis (K : Set (E →L[ℝ] E)) : Prop :=
  K.Nonempty ∧ IsCompact K ∧ ∃ P : Submodule ℝ E, finrank ℝ P = 2 ∧
    ∃ σ : ℝ, 0 < σ ∧ ∀ F ∈ K, ∀ x ∈ P, ‖F x‖ ≤ (1-σ) * ‖x‖

theorem orbit_small_phase_iff (H : E →ₗ[ℝ] E) :
    SmallPhaseHypothesis (orbit H) ↔ Contracts H := by
  constructor
  · rintro ⟨_,_,P,hp,σ,hσ,h⟩
    refine ⟨P,hp,σ,hσ,?_⟩
    intro R hR
    let F := R.toLinearMap.toContinuousLinearMap.comp H.toContinuousLinearMap
    exact h F ((mem_orbit H F).mpr ⟨R,hR,fun _ => rfl⟩)
  · rintro ⟨P,hp,σ,hσ,h⟩
    refine ⟨nonempty_orbit H,compact_orbit H,P,hp,σ,hσ,?_⟩
    intro F hF x hx
    obtain ⟨R,hR,he⟩ := (mem_orbit H F).mp hF
    rw [he]
    exact h R hR x hx

variable {A B : E →ₗ[ℝ] E}

theorem small_phase_after_swap (ha : SPD A) (hb : SPD B) (hs : Separated A B)
    (h2 : 2 ≤ finrank ℝ E) :
    SmallPhaseHypothesis (orbit (relative ha B)) ∨
    SmallPhaseHypothesis (orbit (relative hb A)) := by
  rw [orbit_small_phase_iff, orbit_small_phase_iff]
  exact contracts_after_swap ha hb hs h2

theorem disjoint_orbits (ha : SPD A) (hb : SPD B) (hne : A ≠ B) :
    Disjoint (orbit A) (orbit B) := by
  apply Set.disjoint_left.mpr
  intro F hFa hFb
  obtain ⟨R,_,hR⟩ := (mem_orbit A F).mp hFa
  obtain ⟨S,_,hS⟩ := (mem_orbit B F).mp hFb
  apply hne
  apply ha.eq_of_norm hb
  intro x
  simpa using congrArg norm ((hR x).symm.trans (hS x))

theorem separation_on_orbits (A B : E →ₗ[ℝ] E) :
    Separated A B ↔ ∀ F ∈ orbit A, ∀ G ∈ orbit B,
      1 < finrank ℝ (F.toLinearMap - G.toLinearMap).range := by
  constructor
  · intro h F hF G hG
    obtain ⟨R,hR,hFR⟩ := (mem_orbit A F).mp hF
    obtain ⟨S,hS,hGS⟩ := (mem_orbit B G).mp hG
    have he : F.toLinearMap - G.toLinearMap = diff A B R S := by
      ext x
      change F x - G x = R (A x) - S (B x)
      rw [hFR,hGS]
    rw [he]
    exact h R S hR hS
  · intro h R S hR hS
    let F := R.toLinearMap.toContinuousLinearMap.comp A.toContinuousLinearMap
    let G := S.toLinearMap.toContinuousLinearMap.comp B.toContinuousLinearMap
    exact h F ((mem_orbit A F).mpr ⟨R,hR,fun _ => rfl⟩)
      G ((mem_orbit B G).mpr ⟨S,hS,fun _ => rfl⟩)

end Elastic.Rank
