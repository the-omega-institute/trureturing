/- GID: D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticQuinticDeterminants
   generality: G
   mirror-B: D5/B/S3/Quantum/Matrix/Orthostochastic/OrthostochasticQuinticDeterminants
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: The six orthostochastic quintics admit homogeneous rank-two determinant forms. -/
import Mathlib.Basic.Real.Basic
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.FinCases
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

noncomputable section
set_option autoImplicit false
open scoped Matrix
namespace D5.S3.Quantum.Matrix.Orthostochastic.OrthostochasticQuinticDeterminants

abbrev R3 := Matrix (Fin 3) (Fin 3) ℝ
abbrev V3 := Fin 3 → ℝ

def entryProduct (R S : R3) : R3 := fun i j => R i j * S i j

def crossRow (y z : V3) : V3 :=
  ![y 1 * z 2 - y 2 * z 1,
    y 2 * z 0 - y 0 * z 2,
    y 0 * z 1 - y 1 * z 0]

def oppositeMatrix (x : V3) : R3 :=
  !![0,x 2,x 1; x 2,0,x 0; x 1,x 0,0]

def outer (x y : V3) : R3 := fun i j => x i * y j

/-- The homogeneous quintic without division by the projective coordinate. -/
def quintic (x y z : V3) (s : ℝ) : ℝ :=
    s ^ 2 * (x 0 * x 1 * x 2) +
    s * (
      x 0 ^ 2 * y 0 * z 0 + x 1 ^ 2 * y 1 * z 1 + x 2 ^ 2 * y 2 * z 2 -
      x 0 * x 1 * (y 0 * z 1 + y 1 * z 0) -
      x 0 * x 2 * (y 0 * z 2 + y 2 * z 0) -
      x 1 * x 2 * (y 1 * z 2 + y 2 * z 1)) -
    (x 0 * crossRow y z 1 * crossRow y z 2 +
     x 1 * crossRow y z 0 * crossRow y z 2 +
     x 2 * crossRow y z 0 * crossRow y z 1)

/-- Exact determinant formula, including the homogeneous boundary s=0. -/
theorem homogeneous_determinant (x y z : V3) (s : ℝ) :
    (s • oppositeMatrix x - outer y z - outer z y).det =
      2 * s * quintic x y z s := by
  rw [Matrix.det_fin_three]
  simp [oppositeMatrix, outer, quintic, crossRow]
  ring

private theorem rank_two_determinant (r t : V3) :
    (-outer r t - outer t r).det = 0 := by
  rw [Matrix.det_fin_three]
  simp [outer]
  ring

/-- Actual complementary rotation rows give the rank-two cofactor factorization. -/
theorem crossed_row_factorization (Y Z P Q : V3) :
    let x := fun i => crossRow Y Z i * crossRow P Q i
    let y := fun i => Y i * P i
    let z := fun i => Z i * Q i
    let r := fun i => Y i * Q i
    let t := fun i => Z i * P i
    oppositeMatrix x - outer y z - outer z y = -outer r t - outer t r := by
  dsimp only
  ext i j
  fin_cases i <;> fin_cases j <;> simp [oppositeMatrix, outer, crossRow] <;> ring

private theorem rotation_adjugate (R : R3)
    (hu : Rᵀ * R = 1) (hd : R.det = 1) : Rᵀ = R.adjugate := by
  have hm : R * R.adjugate = 1 := by rw [Matrix.mul_adjugate,hd,one_smul]
  calc
    Rᵀ = Rᵀ * (R * R.adjugate) := by rw [hm,Matrix.mul_one]
    _ = _ := by rw [← Matrix.mul_assoc,hu,Matrix.one_mul]

private theorem rotation_cross (R : R3) (i : Fin 3)
    (hu : Rᵀ * R = 1) (hd : R.det = 1) :
    crossRow (R (i + 1)) (R (i + 2)) = R i := by
  have ha := rotation_adjugate R hu hd
  funext j
  have h := congrArg (fun A : R3 => A j i) ha
  fin_cases i <;> fin_cases j <;>
    simp [Matrix.adjugate_fin_three, crossRow] at h ⊢ <;> linarith

def rowQuintic (M : R3) (i : Fin 3) (s : ℝ) : ℝ :=
  quintic (M i) (M (i + 1)) (M (i + 2)) s

/-- An actual pair of proper rotations makes each row quintic vanish. -/
theorem row_quintic_vanishing (R S : R3) (i : Fin 3)
    (hR : Rᵀ * R = 1) (dR : R.det = 1)
    (hS : Sᵀ * S = 1) (dS : S.det = 1) :
    rowQuintic (entryProduct R S) i 1 = 0 := by
  let Y := R (i + 1)
  let Z := R (i + 2)
  let P := S (i + 1)
  let Q := S (i + 2)
  have hR' : crossRow Y Z = R i := rotation_cross R i hR dR
  have hS' : crossRow P Q = S i := rotation_cross S i hS dS
  have h := crossed_row_factorization Y Z P Q
  dsimp only at h
  rw [hR',hS'] at h
  have he := homogeneous_determinant
    (entryProduct R S i) (entryProduct R S (i + 1)) (entryProduct R S (i + 2)) 1
  rw [one_smul] at he
  have hd : (oppositeMatrix (entryProduct R S i) -
        outer (entryProduct R S (i + 1)) (entryProduct R S (i + 2)) -
        outer (entryProduct R S (i + 2)) (entryProduct R S (i + 1))).det = 0 := by
    change (oppositeMatrix (fun j => R i j * S i j) -
      outer (fun j => Y j * P j) (fun j => Z j * Q j) -
      outer (fun j => Z j * Q j) (fun j => Y j * P j)).det = 0
    rw [h]
    exact rank_two_determinant _ _
  rw [hd] at he
  unfold rowQuintic
  linarith

/-- The full six-form family vanishes on the actual entrywise product of
two proper rotations, including the three complementary column forms. -/
theorem six_quintics_vanishing (R S : R3)
    (hR : Rᵀ * R = 1) (dR : R.det = 1)
    (hS : Sᵀ * S = 1) (dS : S.det = 1) :
    (∀ i, rowQuintic (entryProduct R S) i 1 = 0) ∧
    (∀ i, rowQuintic (entryProduct R S)ᵀ i 1 = 0) := by
  refine ⟨fun i => row_quintic_vanishing R S i hR dR hS dS,?_⟩
  have hRt : (Rᵀ)ᵀ * Rᵀ = 1 := by
    rw [Matrix.transpose_transpose, rotation_adjugate R hR dR,
      Matrix.mul_adjugate,dR,one_smul]
  have hSt : (Sᵀ)ᵀ * Sᵀ = 1 := by
    rw [Matrix.transpose_transpose, rotation_adjugate S hS dS,
      Matrix.mul_adjugate,dS,one_smul]
  intro i
  have h := row_quintic_vanishing Rᵀ Sᵀ i hRt
    (Matrix.det_transpose R ▸ dR) hSt (Matrix.det_transpose S ▸ dS)
  exact h

#print axioms homogeneous_determinant
#print axioms crossed_row_factorization
#print axioms row_quintic_vanishing
#print axioms six_quintics_vanishing

end D5.S3.Quantum.Matrix.Orthostochastic.OrthostochasticQuinticDeterminants
