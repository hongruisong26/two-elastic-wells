import ElasticRankSpectral

/-! Sharp two-plane bounds and the full singular-value criterion. -/
noncomputable section
namespace Elastic.Rank
open Module Submodule
open scoped RealInnerProductSpace
variable {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E] [FiniteDimensional ℝ E]
variable (H : E →ₗ[ℝ] E) {n : ℕ} (hn : finrank ℝ E = n)

theorem axes_dim (i j : Fin n) (hij : i ≠ j) :
    finrank ℝ (span ℝ {axes H hn i, axes H hn j}) = 2 := by
  let b := axes H hn
  have hp := ((b.orthonormal.linearIndependent).linearIndepOn {i,j}).id_image
  rw [Set.image_pair] at hp
  rw [finrank_span_set_eq_ncard hp]
  exact Set.ncard_pair (b.orthonormal.linearIndependent.injective.ne hij)

theorem pair_squares (i j : Fin n) (hij : i ≠ j) (a c : ℝ) :
    ‖a • axes H hn i + c • axes H hn j‖ ^ 2 = a ^ 2 + c ^ 2 ∧
    ‖H (a • axes H hn i + c • axes H hn j)‖ ^ 2 =
      eig H hn i * a ^ 2 + eig H hn j * c ^ 2 := by
  let b := axes H hn
  let T := LinearMap.adjoint H ∘ₗ H
  have hs (k : Fin n) : ⟪b k, b k⟫ = 1 := by
    rw [real_inner_self_eq_norm_sq, b.orthonormal.1 k, one_pow]
  have ho : ⟪b i, b j⟫ = 0 := b.orthonormal.2 hij
  have oh : ⟪b j, b i⟫ = 0 := b.orthonormal.2 hij.symm
  have hgram (x : E) : ‖H x‖ ^ 2 = ⟪T x,x⟫ := by
    rw [LinearMap.comp_apply, LinearMap.adjoint_inner_left, real_inner_self_eq_norm_sq]
  have ha (k : Fin n) : T (b k) = eig H hn k • b k := gram_axis H hn k
  constructor
  · change ‖a • b i + c • b j‖ ^ 2 = _
    rw [← real_inner_self_eq_norm_sq]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hs, ho, oh]
    ring
  · change ‖H (a • b i + c • b j)‖ ^ 2 = _
    rw [hgram, map_add, map_smul, map_smul, ha, ha]
    simp only [inner_add_left, inner_add_right, real_inner_smul_left, real_inner_smul_right, hs, ho, oh]
    ring

theorem axis_bounds (i j : Fin n) (hij : i < j) (x : E)
    (hx : x ∈ span ℝ {axes H hn i, axes H hn j}) :
    sing H hn j * ‖x‖ ≤ ‖H x‖ ∧ ‖H x‖ ≤ sing H hn i * ‖x‖ := by
  obtain ⟨a,c,rfl⟩ := mem_span_pair.mp hx
  obtain ⟨hu,hv⟩ := pair_squares H hn i j hij.ne a c
  have he := eig_antitone H hn hij.le
  constructor
  · apply le_of_sq_le_sq _ (norm_nonneg _)
    rw [mul_pow, sq_sing, hu, hv, mul_add]
    exact add_le_add (mul_le_mul_of_nonneg_right he (sq_nonneg a)) le_rfl
  · apply le_of_sq_le_sq _ (mul_nonneg (show 0 ≤ sing H hn i from Real.sqrt_nonneg _) (norm_nonneg _))
    rw [mul_pow, sq_sing, hu, hv, mul_add]
    exact add_le_add le_rfl (mul_le_mul_of_nonneg_right he (sq_nonneg c))

def UniformPlane : Prop :=
  ∃ P : Submodule ℝ E, finrank ℝ P = 2 ∧ ∃ c : ℝ, 0 ≤ c ∧
    ((c < 1 ∧ ∀ x ∈ P, ‖H x‖ ≤ c * ‖x‖) ∨ (1 < c ∧ ∀ x ∈ P, c * ‖x‖ ≤ ‖H x‖))

def Test (h2 : 2 ≤ n) : Prop :=
  sing H hn ⟨n-2, by omega⟩ < 1 ∨ 1 < sing H hn ⟨1, by omega⟩

theorem uniform_of_test (h2 : 2 ≤ n) : Test H hn h2 → UniformPlane H := by
  rintro (hl | hu)
  · let i : Fin n := ⟨n-2, by omega⟩
    let j : Fin n := ⟨n-1, by omega⟩
    have hij : i < j := by change n-2 < n-1; omega
    exact ⟨_, axes_dim H hn i j hij.ne, sing H hn i, Real.sqrt_nonneg _,
      .inl ⟨hl, fun x hx => (axis_bounds H hn i j hij x hx).2⟩⟩
  · let i : Fin n := ⟨0, by omega⟩
    let j : Fin n := ⟨1, by omega⟩
    have hij : i < j := by change 0 < 1; omega
    exact ⟨_, axes_dim H hn i j hij.ne, sing H hn j, Real.sqrt_nonneg _,
      .inr ⟨hu, fun x hx => (axis_bounds H hn i j hij x hx).1⟩⟩

omit [FiniteDimensional ℝ E] in
theorem definite_of_uniform : UniformPlane H → DefinitePlane H := by
  rintro ⟨P,hp,c,_,h⟩
  refine ⟨P,hp,?_⟩
  rcases h with ⟨h,hx⟩ | ⟨h,hx⟩
  · left
    intro x hv hnz
    exact (hx x hv).trans_lt (mul_lt_of_lt_one_left (norm_pos_iff.mpr hnz) h)
  · right
    intro x hv hnz
    exact (lt_mul_of_one_lt_left (norm_pos_iff.mpr hnz) h).trans_le (hx x hv)

theorem hyperplane_of_not_test (h2 : 2 ≤ n) : ¬Test H hn h2 → IsoHyperplane H := by
  intro h
  have ⟨hl,hu⟩ := not_or.mp h
  apply iso_of_middle H hn h2
  · rw [← sq_sing]
    have hz : 0 ≤ sing H hn ⟨1, by omega⟩ := Real.sqrt_nonneg _
    nlinarith [le_of_not_gt hu]
  · rw [← sq_sing]
    nlinarith [le_of_not_gt hl]

theorem no_link_iff_test (h2 : 2 ≤ n) : ¬Linked H ↔ Test H hn h2 := by
  rw [linked_iff_hyperplane H (by omega)]
  constructor
  · exact fun h => Classical.byContradiction (fun h' => h (hyperplane_of_not_test H hn h2 h'))
  · exact fun h => definite_excludes_hyperplane H (definite_of_uniform H (uniform_of_test H hn h2 h))

theorem no_link_iff_definite (h2 : 2 ≤ finrank ℝ E) : ¬Linked H ↔ DefinitePlane H := by
  constructor
  · exact fun h => definite_of_uniform H (uniform_of_test H rfl h2 ((no_link_iff_test H rfl h2).mp h))
  · intro hd h
    exact definite_excludes_hyperplane H hd ((linked_iff_hyperplane H (by omega)).mp h)

end Elastic.Rank
