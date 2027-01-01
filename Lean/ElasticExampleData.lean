import ElasticRankMatrix
import Mathlib.Algebra.Order.Star.Real
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.NormNum

/-! The eight-atom minor example. All matrices have real entries, and
the probability space is the product Fin 4 × Fin 2. -/
noncomputable section
namespace Elastic.Example
open Matrix Elastic.Rank

abbrev Mat := Matrix (Fin 3) (Fin 3) ℝ
abbrev Index := Fin 4 × Fin 2

def D (a b c : ℝ) : Mat := diagonal ![a,b,c]
def F := D 9 (1/3) (1/3)
def H := D 81 (1/9) (1/9)
def Q : Fin 4 → Mat :=
  ![D 1 1 1, D 1 (-1) (-1), D (-1) 1 (-1), D (-1) (-1) 1]
def A : Fin 2 → Mat := ![D 1 1 1, H]
def atom (k : Index) : Mat := Q k.1 * A k.2
def prob (i : Fin 4) : ℝ := ![124,1,40,40] i / 205
def weight (k : Index) : ℝ := prob k.1 * (1/2)
def well (U : Mat) : Set Mat := {M | ∃ R : Mat, ProperMatrix R ∧ M = R * U}
def W : Set Mat := well 1 ∪ well H

theorem D_one : D 1 1 1 = 1 := by
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [D, Matrix.diagonal_apply, Matrix.one_apply]

theorem D_t (a b c : ℝ) : (D a b c)ᵀ = D a b c := diagonal_transpose _

theorem D_mul (a b c d e f : ℝ) :
    D a b c * D d e f = D (a*d) (b*e) (c*f) := by
  rw [D, D, D, diagonal_mul_diagonal, diagonal_eq_diagonal_iff]
  intro i
  fin_cases i <;> rfl

theorem D_add (a b c d e f : ℝ) :
    D a b c + D d e f = D (a+d) (b+e) (c+f) := by
  rw [D, D, D, diagonal_add, diagonal_eq_diagonal_iff]
  intro i
  fin_cases i <;> rfl

theorem D_smul (r a b c : ℝ) : r • D a b c = D (r*a) (r*b) (r*c) := by
  rw [D, D, ← diagonal_smul, diagonal_eq_diagonal_iff]
  intro i
  fin_cases i <;> rfl

theorem D_det (a b c : ℝ) : (D a b c).det = a*b*c := by
  rw [D, det_diagonal, Fin.prod_univ_three]
  rfl

theorem D_adj (a b c : ℝ) : (D a b c).adjugate = D (b*c) (a*c) (a*b) := by
  rw [adjugate_fin_three]
  ext i j
  fin_cases i <;> fin_cases j <;> norm_num [D, Matrix.diagonal_apply]

theorem Q_proper (i : Fin 4) : ProperMatrix (Q i) := by
  fin_cases i <;> norm_num [ProperMatrix, Q, D_t, D_mul, D_det, D_one]

theorem H_pos : H.PosDef := by
  apply Matrix.PosDef.diagonal
  intro i
  fin_cases i <;> norm_num

theorem F_square : F * F = H := by norm_num [F, H, D_mul]

theorem H_det : H.det = 1 := by norm_num [H, D_det]

theorem F_det : F.det = 1 := by norm_num [F, D_det]

theorem F_gram : Fᵀ * F = H := by rw [show Fᵀ = F from D_t _ _ _, F_square]

theorem H_ne_one : H ≠ 1 := by
  intro h
  have he := congrArg (fun M : Mat => M 0 0) h
  norm_num [H, D] at he

theorem gram_ne_sq : H ≠ H * H := by
  intro h
  have he := congrArg (fun M : Mat => M 0 0) h
  norm_num [H, D_mul, D] at he

end Elastic.Example
