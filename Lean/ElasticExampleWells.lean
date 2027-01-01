import ElasticExampleMinors

/-! Membership, disjointness and exactly eight distinct atoms. -/
noncomputable section
namespace Elastic.Example
open Matrix Elastic.Rank

theorem at_identity (i : Fin 4) : atom (i,0) ∈ well 1 := by
  refine ⟨Q i,Q_proper i,?_⟩
  change Q i * D 1 1 1 = _
  rw [D_one]

theorem at_stretch (i : Fin 4) : atom (i,1) ∈ well H :=
  ⟨Q i,Q_proper i,rfl⟩

theorem atom_mem (k : Index) : atom k ∈ W := by
  rcases k with ⟨i,j⟩
  fin_cases j
  · exact Or.inl (at_identity i)
  · exact Or.inr (at_stretch i)

theorem gram_of_mem {M U : Mat} (h : M ∈ well U) : Mᵀ * M = Uᵀ * U := by
  obtain ⟨R,hr,rfl⟩ := h
  rw [transpose_mul, Matrix.mul_assoc, ← Matrix.mul_assoc Rᵀ, hr.1, one_mul]

theorem gram_left {M : Mat} (h : M ∈ well 1) : Mᵀ * M = 1 := by
  rw [gram_of_mem h, transpose_one, one_mul]

theorem gram_right {M : Mat} (h : M ∈ well H) : Mᵀ * M = H * H := by
  rw [gram_of_mem h, show Hᵀ = H from D_t _ _ _]

theorem outside : F ∉ W := by
  rintro (h | h)
  · exact H_ne_one (F_gram.symm.trans (gram_left h))
  · exact gram_ne_sq (F_gram.symm.trans (gram_right h))

theorem disjoint_wells : Disjoint (well 1) (well H) := by
  refine Set.disjoint_left.mpr ?_
  intro M hl hr
  have he : H * H = 1 := (gram_right hr).symm.trans (gram_left hl)
  have hx := congrArg (fun m : Mat => m 0 0) he
  norm_num [H, D] at hx

theorem Q_injective : Function.Injective Q := by
  intro i j h
  have hx := congrArg (fun M : Mat => M 0 0 + 2 * M 1 1) h
  fin_cases i <;> fin_cases j <;> first | rfl | norm_num [Q, D] at hx

theorem atom_injective : Function.Injective atom := by
  rintro ⟨i,j⟩ ⟨u,w⟩ he
  have hw : j = w := by
    fin_cases j <;> fin_cases w
    · rfl
    · exact False.elim (Set.disjoint_left.mp disjoint_wells (at_identity i)
        (he.symm ▸ at_stretch u))
    · exact False.elim (Set.disjoint_left.mp disjoint_wells (at_identity u)
        (he ▸ at_stretch i))
    · rfl
  subst w
  change Q i * A j = Q u * A j at he
  have hc := congrArg (fun M : Mat => M * (A j).adjugate) he
  simp only [Matrix.mul_assoc, mul_adjugate, A_det, one_smul, mul_one] at hc
  exact Prod.ext (Q_injective hc) rfl

theorem eight_atoms : (Set.range atom).ncard = 8 := by
  rw [Set.ncard_range_of_injective atom_injective]
  simp [Index]

end Elastic.Example
