/- GID: D5/S3/Quantum/Matrix/Orthostochastic/OrthostochasticRotationReconstruction
   generality: I
   mirror-B: D5/B/S3/Quantum/Matrix/Orthostochastic/OrthostochasticRotationReconstruction
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Actual positive weight gates reconstruct a literal pair of proper rotations. -/
import D5.S3.Quantum.Matrix.Orthostochastic.OrthostochasticQuinticDeterminants
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Tactic.FieldSimp

noncomputable section
set_option autoImplicit false
open scoped Matrix
namespace D5.S3.Quantum.Matrix.Orthostochastic.OrthostochasticRotationReconstruction

open OrthostochasticQuinticDeterminants

private def dot (x y : V3) : ℝ := x 0 * y 0 + x 1 * y 1 + x 2 * y 2

private def completeRows (y z : V3) : R3 :=
  fun i => if i = 0 then crossRow y z else if i = 1 then y else z

private theorem completeRows_orthogonal (y z : V3)
    (hy : dot y y = 1) (hz : dot z z = 1) (hyz : dot y z = 0) :
    (completeRows y z)ᵀ * completeRows y z = 1 ∧
      (completeRows y z).det = 1 := by
  let U := completeRows y z
  have hcross : dot (crossRow y z) (crossRow y z) = 1 := by
    have h : dot (crossRow y z) (crossRow y z) =
        dot y y * dot z z - (dot y z) ^ 2 := by
      simp [dot, crossRow]
      ring
    rw [h,hy,hz,hyz]
    norm_num
  have hU : U * Uᵀ = 1 := by
    ext i j
    fin_cases i <;> fin_cases j <;>
      simp [U, completeRows, Matrix.mul_apply, Fin.sum_univ_succ]
    all_goals simp only [dot] at hy hz hyz hcross
    all_goals first | linarith only [hy,hz,hyz,hcross] | (simp [crossRow]; ring)
  have hdet : U.det = 1 := by
    rw [Matrix.det_fin_three]
    have h : (crossRow y z 0) * (y 1 * z 2 - y 2 * z 1) -
        (crossRow y z 1) * (y 0 * z 2 - y 2 * z 0) +
        (crossRow y z 2) * (y 0 * z 1 - y 1 * z 0) = 1 := by
      calc
        _ = dot (crossRow y z) (crossRow y z) := by simp [dot,crossRow]; ring
        _ = 1 := hcross
    simp [U, completeRows] 
    linarith only [h]
  have hAdj : Uᵀ = U.adjugate := by
    have ha : U.adjugate * U = 1 := by rw [Matrix.adjugate_mul,hdet,one_smul]
    calc
      Uᵀ = (U.adjugate * U) * Uᵀ := by rw [ha,Matrix.one_mul]
      _ = _ := by rw [Matrix.mul_assoc,hU,Matrix.mul_one]
  refine ⟨?_,hdet⟩
  change Uᵀ * U = 1
  rw [hAdj,Matrix.adjugate_mul,hdet,one_smul]

private theorem opposite_injective : Function.Injective oppositeMatrix := by
  intro x y h
  funext i
  fin_cases i
  · exact congrArg (fun M : R3 => M 1 2) h
  · exact congrArg (fun M : R3 => M 0 2) h
  · exact congrArg (fun M : R3 => M 0 1) h

/-- Actual finite weight and norm gates reconstruct two proper rotations,
with no extra row or cofactor compatibility assumption. -/
theorem weight_gates_rotation_product (x y z r t p : V3) (sigma : ℝ)
    (hy : ∀ j, y j ≠ 0) (hp : ∀ j, 0 < p j) (hs : 0 < sigma)
    (hfactor : outer y z + outer z y - oppositeMatrix x = outer r t + outer t r)
    (hP : p 0 + p 1 + p 2 = 1)
    (hA : (t 0 / y 0) * p 0 + (t 1 / y 1) * p 1 + (t 2 / y 2) * p 2 = 0)
    (hS : (t 0 / y 0)^2 * p 0 + (t 1 / y 1)^2 * p 1 + (t 2 / y 2)^2 * p 2 = sigma^2)
    (hN : y 0^2 / p 0 + y 1^2 / p 1 + y 2^2 / p 2 = 1)
    (hM : y 0 * r 0 / p 0 + y 1 * r 1 / p 1 + y 2 * r 2 / p 2 = 0)
    (hR : sigma^2 * (r 0^2 / p 0 + r 1^2 / p 1 + r 2^2 / p 2) = 1) :
    ∃ A B : R3, Aᵀ * A = 1 ∧ A.det = 1 ∧ Bᵀ * B = 1 ∧ B.det = 1 ∧
      entryProduct A B = (fun i => if i = 0 then x else if i = 1 then y else z) := by
  let Y : V3 := fun j => Real.sqrt (p j)
  let Z : V3 := fun j => (t j / y j) * Y j / sigma
  let P : V3 := fun j => y j / Y j
  let Q : V3 := fun j => sigma * r j / Y j
  have hYpos (j : Fin 3) : 0 < Y j := Real.sqrt_pos.2 (hp j)
  have hs0 : sigma ≠ 0 := ne_of_gt hs
  have hYsq (j : Fin 3) : Y j * Y j = p j := by
    exact Real.mul_self_sqrt (le_of_lt (hp j))
  have hZZ (j : Fin 3) : Z j * Z j = (t j / y j)^2 * p j / sigma^2 := by
    dsimp only [Z]
    field_simp
    rw [← hYsq j]
    ring
  have hYZ (j : Fin 3) : Y j * Z j = (t j / y j) * p j / sigma := by
    dsimp only [Z]
    field_simp
    rw [← hYsq j]
    ring
  have hPP (j : Fin 3) : P j * P j = y j^2 / p j := by
    dsimp only [P]
    field_simp [ne_of_gt (hYpos j),ne_of_gt (hp j)]
    rw [← hYsq j]
    ring
  have hPQ (j : Fin 3) : P j * Q j = sigma * (y j * r j / p j) := by
    dsimp only [P,Q]
    field_simp [ne_of_gt (hYpos j),ne_of_gt (hp j)]
    rw [← hYsq j]
    ring
  have hQQ (j : Fin 3) : Q j * Q j = sigma^2 * (r j^2 / p j) := by
    dsimp only [Q]
    field_simp [ne_of_gt (hYpos j),ne_of_gt (hp j)]
    rw [← hYsq j]
    ring
  have hYY : dot Y Y = 1 := by simpa [dot,hYsq] using hP
  have hZZ' : dot Z Z = 1 := by
    simp only [dot,hZZ,← add_div,hS,div_self (pow_ne_zero _ hs0)]
  have hYZ' : dot Y Z = 0 := by simp only [dot,hYZ,← add_div,hA,zero_div]
  have hPP' : dot P P = 1 := by simpa [dot,hPP] using hN
  have hPQ' : dot P Q = 0 := by simp only [dot,hPQ,← mul_add,hM,mul_zero]
  have hQQ' : dot Q Q = 1 := by simpa [dot,hQQ,← mul_add] using hR
  have hd (j : Fin 3) : y j * z j = r j * t j := by
    have h := congrArg (fun A : R3 => A j j) hfactor
    fin_cases j <;> simp [outer, oppositeMatrix] at h ⊢ <;> linarith
  have hYP (j : Fin 3) : Y j * P j = y j := by
    dsimp only [P]
    field_simp [ne_of_gt (hYpos j)]
  have hZQ (j : Fin 3) : Z j * Q j = z j := by
    dsimp only [Z,Q]
    field_simp [hs0,hy j,ne_of_gt (hYpos j)]
    nlinarith only [hd j]
  have hYQ (j : Fin 3) : Y j * Q j = sigma * r j := by
    dsimp only [Q]
    field_simp [ne_of_gt (hYpos j)]
  have hZP (j : Fin 3) : Z j * P j = t j / sigma := by
    dsimp only [P,Z]
    field_simp [hs0,hy j,ne_of_gt (hYpos j)]
  have h1 : (fun j => Y j * P j) = y := funext hYP
  have h2 : (fun j => Z j * Q j) = z := funext hZQ
  have h3 : (fun j => Y j * Q j) = fun j => sigma * r j := funext hYQ
  have h4 : (fun j => Z j * P j) = fun j => t j / sigma := funext hZP
  have h := crossed_row_factorization Y Z P Q
  dsimp only at h
  rw [h1,h2,h3,h4] at h
  have hr1 : outer (fun j => sigma * r j) (fun j => t j / sigma) = outer r t := by
    ext i j
    simp [outer]
    field_simp [hs0]
  have hr2 : outer (fun j => t j / sigma) (fun j => sigma * r j) = outer t r := by
    ext i j
    simp [outer]
    field_simp [hs0]
  rw [hr1,hr2] at h
  have hr : (fun j => crossRow Y Z j * crossRow P Q j) = x := by
    apply opposite_injective
    ext i j
    have h' := congrArg (fun A : R3 => A i j) h
    have hf := congrArg (fun A : R3 => A i j) hfactor
    simp [outer] at h' hf ⊢
    linarith only [h',hf]
  obtain ⟨ha,da⟩ := completeRows_orthogonal Y Z hYY hZZ' hYZ'
  obtain ⟨hb,db⟩ := completeRows_orthogonal P Q hPP' hQQ' hPQ'
  refine ⟨completeRows Y Z,completeRows P Q,ha,da,hb,db,?_⟩
  ext i j
  fin_cases i
  · exact congrFun hr j
  · exact hYP j
  · exact hZQ j

#print axioms weight_gates_rotation_product
end D5.S3.Quantum.Matrix.Orthostochastic.OrthostochasticRotationReconstruction
