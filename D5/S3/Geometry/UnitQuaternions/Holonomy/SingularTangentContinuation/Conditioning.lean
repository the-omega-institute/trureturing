/- GID: D5/S3/Geometry/UnitQuaternions/Holonomy/SingularTangentContinuation/Conditioning
   generality: I
   mirror-B: D5/B/S3/Geometry/UnitQuaternions/Holonomy/SingularTangentContinuation/Conditioning
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [gid:D5/S3/Geometry/UnitQuaternions/Holonomy/SingularTangentContinuation/Kernel, gid:D5/S3/Geometry/UnitQuaternions/Holonomy/SingularTangentContinuation/QuadraticEnergy]
   utility: none
   digest: The physical singular joint readout has exact Frobenius condition numbers for quarter and third turns. -/

import D5.S3.Geometry.UnitQuaternions.Holonomy.SingularTangentContinuation.Kernel
import D5.S3.Geometry.UnitQuaternions.Holonomy.SingularTangentContinuation.QuadraticEnergy
import Mathlib.Analysis.Real.Sqrt
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.LinearCombination
import Mathlib.Tactic.FieldSimp
import Mathlib.Analysis.Matrix.Normed
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Analysis.Matrix.Spectrum

open Matrix Unitary Polynomial
open scoped Matrix

set_option autoImplicit false

noncomputable section

namespace D5.S3.Geometry.UnitQuaternions.Holonomy.SingularTangentContinuation.Conditioning

open Kernel QuadraticEnergy

def quarterPolynomial : Polynomial ℝ :=
  (X - 15) * (X^2 - 27*X + 80) * (X - 1)^2 * (X^2 - 8*X + 8)^2

def thirdPolynomial : Polynomial ℝ :=
  (X - 18) * (X^2 - 22*X + 64) * (X - 3)^2 * (X^2 - 7*X + 4)^2

def quarterHigh : ℝ := (27 + Real.sqrt 409) / 2
def thirdLow : ℝ := (7 - Real.sqrt 33) / 2
def thirdHigh : ℝ := 11 + Real.sqrt 57

private theorem quarter_root_iff (x : ℝ) :
    quarterPolynomial.eval x = 0 ↔
      x = 15 ∨ x = (27 - Real.sqrt 409) / 2 ∨ x = quarterHigh ∨
        x = 1 ∨ x = 4 - 2 * Real.sqrt 2 ∨ x = 4 + 2 * Real.sqrt 2 := by
  have r409 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 409)
  have r2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have factor27 : x^2 - 27*x + 80 =
      (x - (27 - Real.sqrt 409) / 2) * (x - quarterHigh) := by
    unfold quarterHigh
    linear_combination 1/4 * r409
  have factor8 : x^2 - 8*x + 8 =
      (x - (4 - 2 * Real.sqrt 2)) * (x - (4 + 2 * Real.sqrt 2)) := by
    linear_combination 4 * r2
  simp [quarterPolynomial, factor27, factor8, mul_eq_zero, sub_eq_zero, or_assoc]

private theorem third_root_iff (x : ℝ) :
    thirdPolynomial.eval x = 0 ↔
      x = 18 ∨ x = 11 - Real.sqrt 57 ∨ x = thirdHigh ∨
        x = 3 ∨ x = thirdLow ∨ x = (7 + Real.sqrt 33) / 2 := by
  have r57 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 57)
  have r33 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 33)
  have factor22 : x^2 - 22*x + 64 = (x - (11 - Real.sqrt 57)) * (x - thirdHigh) := by
    unfold thirdHigh
    linear_combination r57
  have factor7 : x^2 - 7*x + 4 = (x - thirdLow) * (x - (7 + Real.sqrt 33) / 2) := by
    unfold thirdLow
    linear_combination 1/4 * r33
  simp [thirdPolynomial, factor22, factor7, mul_eq_zero, sub_eq_zero, or_assoc]

theorem quarter_root_extrema :
    IsLeast {x | quarterPolynomial.eval x = 0} 1 ∧
    IsGreatest {x | quarterPolynomial.eval x = 0} quarterHigh := by
  have r409 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 409)
  have r2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have h409low : 20 < Real.sqrt 409 := by nlinarith [Real.sqrt_nonneg 409]
  have h409high : Real.sqrt 409 < 21 := by nlinarith [Real.sqrt_nonneg 409]
  have h2high : Real.sqrt 2 < 3 / 2 := by nlinarith [Real.sqrt_nonneg 2]
  refine ⟨⟨(quarter_root_iff _).2 (by simp), ?_⟩,
    ⟨(quarter_root_iff _).2 (by simp), ?_⟩⟩
  · intro x hx
    rcases (quarter_root_iff _).1 hx with eq | eq | eq | eq | eq | eq <;> rw [eq]
    all_goals try unfold quarterHigh
    all_goals linarith [Real.sqrt_nonneg 2]
  · intro x hx
    rcases (quarter_root_iff _).1 hx with eq | eq | eq | eq | eq | eq <;> rw [eq]
    all_goals try unfold quarterHigh
    all_goals linarith [Real.sqrt_nonneg 2]

theorem third_root_extrema :
    IsLeast {x | thirdPolynomial.eval x = 0} thirdLow ∧
    IsGreatest {x | thirdPolynomial.eval x = 0} thirdHigh := by
  have r57 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 57)
  have r33 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 33)
  have h57low : 7 < Real.sqrt 57 := by nlinarith [Real.sqrt_nonneg 57]
  have h57high : Real.sqrt 57 < 8 := by nlinarith [Real.sqrt_nonneg 57]
  have h33low : 11/2 < Real.sqrt 33 := by nlinarith [Real.sqrt_nonneg 33]
  have h33high : Real.sqrt 33 < 6 := by nlinarith [Real.sqrt_nonneg 33]
  refine ⟨⟨(third_root_iff _).2 (by simp), ?_⟩,
    ⟨(third_root_iff _).2 (by simp), ?_⟩⟩
  · intro x hx
    rcases (third_root_iff _).1 hx with eq | eq | eq | eq | eq | eq <;>
      rw [eq] <;> simp only [thirdLow, thirdHigh] <;> linarith
  · intro x hx
    rcases (third_root_iff _).1 hx with eq | eq | eq | eq | eq | eq <;>
      rw [eq] <;> simp only [thirdLow, thirdHigh] <;> linarith

theorem quarter_condition_less_than_third : 0 < thirdLow ∧
    quarterHigh < thirdHigh / thirdLow ∧
    thirdHigh / thirdLow = 8 * (11 + Real.sqrt 57) / (28 - 4 * Real.sqrt 33) := by
  have r409 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 409)
  have r57 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 57)
  have r33 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 33)
  have h409high : Real.sqrt 409 < 21 := by nlinarith [Real.sqrt_nonneg 409]
  have h57low : 7 < Real.sqrt 57 := by nlinarith [Real.sqrt_nonneg 57]
  have h33low : 11/2 < Real.sqrt 33 := by nlinarith [Real.sqrt_nonneg 33]
  have h33high : Real.sqrt 33 < 6 := by nlinarith [Real.sqrt_nonneg 33]
  have lowpos : 0 < thirdLow := by unfold thirdLow; linarith
  refine ⟨lowpos, ?_, ?_⟩
  · have first : quarterHigh < 24 := by unfold quarterHigh; linarith
    have second : 24 < thirdHigh / thirdLow := by
      apply (lt_div_iff₀ lowpos).2
      unfold thirdHigh thirdLow
      linarith
    exact first.trans second
  · have denom : 28 - 4 * Real.sqrt 33 = 8 * thirdLow := by unfold thirdLow; ring
    rw [denom]
    change thirdHigh / thirdLow = (8 * thirdHigh) / (8 * thirdLow)
    exact (mul_div_mul_left _ _ (by norm_num : (8 : ℝ) ≠ 0)).symm

abbrev CoeffFrame (R : Type) := Matrix Axis Axis R

private def coordinate (k : Fin 9) : Axis × Axis :=
  ![((0, 0) : Axis × Axis), (0, 1), (0, 2), (1, 0), (1, 1), (1, 2), (2, 0), (2, 1), (2, 2)] k

private def unitFrame {R : Type} [Zero R] [One R] (k : Fin 9) : CoeffFrame R := fun i j =>
  if (i,j) = coordinate k then 1 else 0

private def scaledRead {R : Type} [Ring R] (A : CoeffFrame R) : CoeffFrame R := fun i j =>
  if i = j then A i i + A.trace else A i j - A j i

def scaledNormal {R : Type} [Ring R] (T : CoeffFrame R) : Matrix (Fin 9) (Fin 9) R := fun i j =>
  ∑ k : Fin 9, (
    (scaledRead (unitFrame i) (coordinate k).1 (coordinate k).2 *
      scaledRead (unitFrame j) (coordinate k).1 (coordinate k).2) +
    (scaledRead (T * unitFrame i) (coordinate k).1 (coordinate k).2 *
      scaledRead (T * unitFrame j) (coordinate k).1 (coordinate k).2))

private def joinBlocks {R : Type} [Zero R] {m n : ℕ} (A : Matrix (Fin m) (Fin m) R)
    (B : Matrix (Fin n) (Fin n) R) : Matrix (Fin (m + n)) (Fin (m + n)) R :=
  reindex finSumFinEquiv finSumFinEquiv (Matrix.fromBlocks A 0 0 B)

private theorem join_blocks_charpoly {m n : ℕ} (A : Matrix (Fin m) (Fin m) ℝ)
    (B : Matrix (Fin n) (Fin n) ℝ) :
    (joinBlocks A B).charpoly = A.charpoly * B.charpoly := by
  rw [joinBlocks, Matrix.charpoly_reindex, Matrix.charpoly_fromBlocks_zero₁₂]

private def blocks {R : Type} [Zero R] (a b c : R) (P Q T : Matrix (Fin 2) (Fin 2) R) :
    Matrix (Fin 9) (Fin 9) R :=
  joinBlocks !![a] (joinBlocks P (joinBlocks !![b] (joinBlocks !![c] (joinBlocks Q T))))

private def quarterBlocks {R : Type} [Ring R] : Matrix (Fin 9) (Fin 9) R :=
  blocks 15 1 1 !![12,20;5,15] !![4,8;1,4] !![4,8;1,4]

private def thirdBlocks {R : Type} [Ring R] : Matrix (Fin 9) (Fin 9) R :=
  blocks 18 3 3 !![18,-2;-4,4] !![3,-2;-4,4] !![3,-2;-4,4]

def quarterRotation {R : Type} [Ring R] : CoeffFrame R := !![1,0,0;0,0,-1;0,1,0]
def thirdRotation {R : Type} [Ring R] : CoeffFrame R := !![0,0,1;1,0,0;0,1,0]
private def quarterBasis : Matrix (Fin 9) (Fin 9) ℤ :=
  !![0, 1, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 1, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 0, 1, 0;
  0, 0, 0, 0, 0, 0, -2, 0, -2;
  1, 0, 1, 1, 0, 0, 0, 0, 0;
  -1, 0, 1, 0, 1, 0, 0, 0, 0;
  0, 0, 0, 0, 0, 0, 2, 0, -2;
  1, 0, -1, 0, 1, 0, 0, 0, 0;
  1, 0, 1, -1, 0, 0, 0, 0, 0]

private def quarterBasisInverseScaled : Matrix (Fin 9) (Fin 9) ℤ :=
  !![0, 0, 0, 0, 1, -1, 0, 1, 1;
  4, 0, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, 0, 1, 1, 0, -1, 1;
  0, 0, 0, 0, 2, 0, 0, 0, -2;
  0, 0, 0, 0, 0, 2, 0, 2, 0;
  0, 4, 0, 0, 0, 0, 0, 0, 0;
  0, 0, 0, -1, 0, 0, 1, 0, 0;
  0, 0, 4, 0, 0, 0, 0, 0, 0;
  0, 0, 0, -1, 0, 0, -1, 0, 0]

private def thirdBasis : Matrix (Fin 9) (Fin 9) ℤ :=
  !![1, 1, 0, 0, -1, 0, 0, -1, 0;
  -1, 1, 0, 1, 0, -1, 0, 0, 0;
  0, 0, 1, 0, 0, 0, 1, 0, 1;
  0, 0, 1, 0, 0, 0, -1, 0, 0;
  1, 1, 0, 1, 1, 1, 0, 1, 0;
  -1, 1, 0, 0, 1, 0, 0, -1, 0;
  -1, 1, 0, -1, -1, 1, 0, 1, 0;
  0, 0, 1, 0, 0, 0, 0, 0, -1;
  1, 1, 0, -1, 0, -1, 0, 0, 0]

private def thirdBasisInverseScaled : Matrix (Fin 9) (Fin 9) ℤ :=
  !![1, -1, 0, 0, 1, -1, -1, 0, 1;
  1, 1, 0, 0, 1, 1, 1, 0, 1;
  0, 0, 2, 2, 0, 0, 0, 2, 0;
  1, 2, 0, 0, 1, -1, -1, 0, -2;
  -2, -1, 0, 0, 1, 2, -1, 0, 1;
  1, -2, 0, 0, 1, 1, 1, 0, -2;
  0, 0, 2, -4, 0, 0, 0, 2, 0;
  -2, 1, 0, 0, 1, -2, 1, 0, 1;
  0, 0, 2, 2, 0, 0, 0, -4, 0]

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem quarter_integer_certificate :
    quarterBasisInverseScaled * quarterBasis = (4 : ℤ) • (1 : Matrix (Fin 9) (Fin 9) ℤ) ∧
    scaledNormal (quarterRotation : CoeffFrame ℤ) * quarterBasis = quarterBasis * quarterBlocks := by
  decide +kernel

set_option maxRecDepth 30000 in
set_option maxHeartbeats 4000000 in
private theorem third_integer_certificate :
    thirdBasisInverseScaled * thirdBasis = (6 : ℤ) • (1 : Matrix (Fin 9) (Fin 9) ℤ) ∧
    scaledNormal (thirdRotation : CoeffFrame ℤ) * thirdBasis = thirdBasis * thirdBlocks := by
  decide +kernel


private theorem map_scaled_normal {R S : Type} [Ring R] [Ring S] (f : R →+* S)
    (M : CoeffFrame R) : f.mapMatrix (scaledNormal M) = scaledNormal (f.mapMatrix M) := by
  have units (k : Fin 9) : f.mapMatrix (unitFrame k : CoeffFrame R) = unitFrame k := by
    ext i j
    by_cases eq : (i,j) = coordinate k <;> simp [RingHom.mapMatrix_apply, unitFrame, eq]
  have observe (A : CoeffFrame R) (i j : Axis) :
      f (scaledRead A i j) = scaledRead (f.mapMatrix A) i j := by
    by_cases eq : i = j
    · simp [scaledRead, eq, RingHom.mapMatrix_apply, Matrix.trace]
    · simp [scaledRead, eq, RingHom.mapMatrix_apply]
  ext i j
  change f (scaledNormal M i j) = scaledNormal (f.mapMatrix M) i j
  unfold scaledNormal
  simp only [map_sum, map_add, map_mul, observe, units]

private theorem map_join {R S : Type} [Ring R] [Ring S] {m n : ℕ} (f : R →+* S)
    (A : Matrix (Fin m) (Fin m) R) (B : Matrix (Fin n) (Fin n) R) :
    (joinBlocks A B).map f = joinBlocks (A.map f) (B.map f) := by
  ext i j
  let e : Fin m ⊕ Fin n ≃ Fin (m + n) := finSumFinEquiv
  change f (Matrix.fromBlocks A 0 0 B (e.symm i) (e.symm j)) =
    Matrix.fromBlocks (A.map f) 0 0 (B.map f) (e.symm i) (e.symm j)
  cases hi : e.symm i <;> cases hj : e.symm j <;> simp

private theorem map_fin_one {R S : Type} (f : R → S) (a : R) :
    (!![a] : Matrix (Fin 1) (Fin 1) R).map f = !![f a] := by
  ext i j
  fin_cases i
  fin_cases j
  rfl

private theorem map_fin_two {R S : Type} (f : R → S) (a b c d : R) :
    (!![a,b;c,d] : Matrix (Fin 2) (Fin 2) R).map f = !![f a,f b;f c,f d] := by
  ext i j
  fin_cases i <;> fin_cases j <;> rfl

private theorem map_quarter_rotation {R S : Type} [Ring R] [Ring S] (f : R →+* S) :
    f.mapMatrix (quarterRotation : CoeffFrame R) = (quarterRotation : CoeffFrame S) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [quarterRotation, RingHom.mapMatrix_apply]

private theorem map_third_rotation {R S : Type} [Ring R] [Ring S] (f : R →+* S) :
    f.mapMatrix (thirdRotation : CoeffFrame R) = (thirdRotation : CoeffFrame S) := by
  ext i j
  fin_cases i <;> fin_cases j <;> simp [thirdRotation, RingHom.mapMatrix_apply]

private theorem map_quarter_blocks {R S : Type} [Ring R] [Ring S] (f : R →+* S) :
    f.mapMatrix (quarterBlocks : Matrix (Fin 9) (Fin 9) R) =
      (quarterBlocks : Matrix (Fin 9) (Fin 9) S) := by
  change (quarterBlocks : Matrix (Fin 9) (Fin 9) R).map f = _
  unfold quarterBlocks blocks
  simp only [map_join (m := 1) (n := 8) f, map_join (m := 2) (n := 6) f,
    map_join (m := 1) (n := 5) f, map_join (m := 1) (n := 4) f,
    map_join (m := 2) (n := 2) f, map_fin_two, map_fin_one, map_one, map_ofNat]

private theorem map_third_blocks {R S : Type} [Ring R] [Ring S] (f : R →+* S) :
    f.mapMatrix (thirdBlocks : Matrix (Fin 9) (Fin 9) R) =
      (thirdBlocks : Matrix (Fin 9) (Fin 9) S) := by
  change (thirdBlocks : Matrix (Fin 9) (Fin 9) R).map f = _
  unfold thirdBlocks blocks
  simp only [map_join (m := 1) (n := 8) f, map_join (m := 2) (n := 6) f,
    map_join (m := 1) (n := 5) f, map_join (m := 1) (n := 4) f,
    map_join (m := 2) (n := 2) f, map_fin_two, map_fin_one, map_neg, map_ofNat]

private theorem unit_from_scaled_left_inverse (P Q : Matrix (Fin 9) (Fin 9) ℤ)
    (d : ℤ) (hne : d ≠ 0) (h : Q * P = d • (1 : Matrix (Fin 9) (Fin 9) ℤ)) :
    ((d : ℝ)⁻¹ • (Int.castRingHom ℝ).mapMatrix Q) *
      (Int.castRingHom ℝ).mapMatrix P = 1 := by
  let f : Matrix (Fin 9) (Fin 9) ℤ →+* Matrix (Fin 9) (Fin 9) ℝ :=
    (Int.castRingHom ℝ).mapMatrix
  have cast : f (Q * P) = f (d • 1) := congrArg f h
  rw [map_mul, map_zsmul, map_one, ← Int.cast_smul_eq_zsmul ℝ] at cast
  change ((d : ℝ)⁻¹ • f Q) * f P = _
  rw [Matrix.smul_mul, cast, smul_smul, inv_mul_cancel₀ (by exact_mod_cast hne), one_smul]

private theorem quarter_similar :
    ∃ P Q : Matrix (Fin 9) (Fin 9) ℝ, Q * P = 1 ∧
      scaledNormal (quarterRotation : CoeffFrame ℝ) * P = P * quarterBlocks := by
  let f : Matrix (Fin 9) (Fin 9) ℤ →+* Matrix (Fin 9) (Fin 9) ℝ :=
    (Int.castRingHom ℝ).mapMatrix
  have h := quarter_integer_certificate.2
  have cast : f (scaledNormal (quarterRotation : CoeffFrame ℤ) * quarterBasis) =
      f (quarterBasis * quarterBlocks) := congrArg f h
  change (Int.castRingHom ℝ).mapMatrix _ = (Int.castRingHom ℝ).mapMatrix _ at cast
  rw [map_mul, map_mul, map_scaled_normal, map_quarter_rotation, map_quarter_blocks] at cast
  exact ⟨f quarterBasis, (4 : ℝ)⁻¹ • f quarterBasisInverseScaled,
    unit_from_scaled_left_inverse _ _ 4 (by decide) quarter_integer_certificate.1, cast⟩

private theorem third_similar :
    ∃ P Q : Matrix (Fin 9) (Fin 9) ℝ, Q * P = 1 ∧
      scaledNormal (thirdRotation : CoeffFrame ℝ) * P = P * thirdBlocks := by
  let f : Matrix (Fin 9) (Fin 9) ℤ →+* Matrix (Fin 9) (Fin 9) ℝ :=
    (Int.castRingHom ℝ).mapMatrix
  have h := third_integer_certificate.2
  have cast : f (scaledNormal (thirdRotation : CoeffFrame ℤ) * thirdBasis) =
      f (thirdBasis * thirdBlocks) := congrArg f h
  change (Int.castRingHom ℝ).mapMatrix _ = (Int.castRingHom ℝ).mapMatrix _ at cast
  rw [map_mul, map_mul, map_scaled_normal, map_third_rotation, map_third_blocks] at cast
  exact ⟨f thirdBasis, (6 : ℝ)⁻¹ • f thirdBasisInverseScaled,
    unit_from_scaled_left_inverse _ _ 6 (by decide) third_integer_certificate.1, cast⟩
private theorem charpoly_of_change_basis (N P Q B : Matrix (Fin 9) (Fin 9) ℝ)
    (leftInv : Q * P = 1) (h : N * P = P * B) : N.charpoly = B.charpoly := by
  have rightInv : P * Q = 1 := mul_eq_one_comm.mp leftInv
  calc
    N.charpoly = (N * P * Q).charpoly := by rw [mul_assoc, rightInv, mul_one]
    _ = (P * B * Q).charpoly := by rw [h]
    _ = B.charpoly := by
      rw [Matrix.charpoly_mul_comm, ← mul_assoc, leftInv, one_mul]

private theorem blocks_charpoly (a b c : ℝ) (P Q T : Matrix (Fin 2) (Fin 2) ℝ) :
    (blocks a b c P Q T).charpoly =
      (X - C a) * P.charpoly * (X - C b) * (X - C c) * Q.charpoly * T.charpoly := by
  have single (d : ℝ) : (!![d] : Matrix (Fin 1) (Fin 1) ℝ).charpoly = X - C d := by
    simp [Matrix.charpoly, Matrix.charmatrix, Matrix.scalar_apply]
  unfold blocks
  rw [join_blocks_charpoly (!![a] : Matrix (Fin 1) (Fin 1) ℝ),
    join_blocks_charpoly P, join_blocks_charpoly (!![b] : Matrix (Fin 1) (Fin 1) ℝ),
    join_blocks_charpoly (!![c] : Matrix (Fin 1) (Fin 1) ℝ), join_blocks_charpoly Q]
  simp only [single]
  ring

private theorem two_by_two_charpoly (a b c d : ℝ) :
    (!![a,b;c,d] : Matrix (Fin 2) (Fin 2) ℝ).charpoly =
      (X - C a) * (X - C d) - C b * C c := by
  simp [Matrix.charpoly, Matrix.charmatrix, Matrix.det_fin_two, Matrix.scalar_apply]

theorem quarter_normal_charpoly :
    (scaledNormal (quarterRotation : CoeffFrame ℝ)).charpoly =
      (X - 15) * (X^2 - 27*X + 80) * (X - 1)^2 * (X^2 - 8*X + 8)^2 := by
  obtain ⟨P,Q,hinv,heq⟩ := quarter_similar
  rw [charpoly_of_change_basis _ _ _ _ hinv heq]
  norm_num [quarterBlocks, blocks_charpoly, two_by_two_charpoly, map_ofNat]
  ring

theorem third_normal_charpoly :
    (scaledNormal (thirdRotation : CoeffFrame ℝ)).charpoly =
      (X - 18) * (X^2 - 22*X + 64) * (X - 3)^2 * (X^2 - 7*X + 4)^2 := by
  obtain ⟨P,Q,hinv,heq⟩ := third_similar
  rw [charpoly_of_change_basis _ _ _ _ hinv heq]
  norm_num [thirdBlocks, blocks_charpoly, two_by_two_charpoly, map_ofNat]
  ring

theorem quarter_scaled_spectrum_extrema :
    IsLeast (spectrum ℝ (scaledNormal (quarterRotation : CoeffFrame ℝ))) 1 ∧
    IsGreatest (spectrum ℝ (scaledNormal (quarterRotation : CoeffFrame ℝ))) quarterHigh := by
  have e : spectrum ℝ (scaledNormal (quarterRotation : CoeffFrame ℝ)) =
      {x | quarterPolynomial.eval x = 0} := by
    ext x
    rw [Matrix.mem_spectrum_iff_not_isUnit_eval_charpoly, quarter_normal_charpoly]
    simp only [isUnit_iff_ne_zero, not_not, Set.mem_ofPred_eq, quarterPolynomial]
  rw [e]
  exact quarter_root_extrema

theorem third_scaled_spectrum_extrema :
    IsLeast (spectrum ℝ (scaledNormal (thirdRotation : CoeffFrame ℝ))) thirdLow ∧
    IsGreatest (spectrum ℝ (scaledNormal (thirdRotation : CoeffFrame ℝ))) thirdHigh := by
  have e : spectrum ℝ (scaledNormal (thirdRotation : CoeffFrame ℝ)) =
      {x | thirdPolynomial.eval x = 0} := by
    ext x
    rw [Matrix.mem_spectrum_iff_not_isUnit_eval_charpoly, third_normal_charpoly]
    simp only [isUnit_iff_ne_zero, not_not, Set.mem_ofPred_eq, thirdPolynomial]
  rw [e]
  exact third_root_extrema

private theorem coordinate_bijective : Function.Bijective coordinate :=
  ⟨by
    change ∀ i j : Fin 9, coordinate i = coordinate j → i = j
    decide +kernel, by
    change ∀ u : Axis × Axis, ∃ i : Fin 9, coordinate i = u
    decide +kernel⟩

private def cellOrder : Fin 9 ≃ Axis × Axis := Equiv.ofBijective coordinate coordinate_bijective

private theorem scaled_read_eq (A : Frame) (i j : Axis) : scaledRead A i j = 4 * singularRead A i j := by
  by_cases eq : i = j <;> simp [scaledRead, singularRead, eq] <;> ring

private def jointCoefficients (R : Frame) : Matrix (Bool × Fin 9) (Fin 9) ℝ :=
  fun k j =>
    if k.1 then scaledRead (R * unitFrame j) (coordinate k.2).1 (coordinate k.2).2
    else scaledRead (unitFrame j) (coordinate k.2).1 (coordinate k.2).2

theorem scaled_normal_is_gram (R : Frame) :
    scaledNormal R = (jointCoefficients R)ᵀ * jointCoefficients R := by
  ext i j
  rw [Matrix.mul_apply, Fintype.sum_prod_type]
  conv_rhs => rw [← Finset.sum_comm]
  simp [scaledNormal, jointCoefficients, add_comm]

private theorem unit_expansion (A : Frame) :
    (∑ i : Fin 9, (A (coordinate i).1 (coordinate i).2) • unitFrame i) = A := by
  ext i j
  have ck : coordinate (cellOrder.symm (i,j)) = (i,j) := cellOrder.apply_symm_apply (i,j)
  have eq (k : Fin 9) : ((i,j) = coordinate k) ↔ cellOrder.symm (i,j) = k := by
    constructor
    · intro h
      apply coordinate_bijective.injective
      exact ck.trans h
    · intro h
      rw [← h, ck]
  simp [unitFrame, Matrix.sum_apply, eq, ck]

private def coordinateVector (A : Frame) : Fin 9 → ℝ :=
  fun i => A (coordinate i).1 (coordinate i).2

theorem coefficients_read_actual_frames (R A : Frame) (k : Bool × Fin 9) :
    (jointCoefficients R *ᵥ coordinateVector A) k =
      (if k.1 then 4 * singularRead (R * A) (coordinate k.2).1 (coordinate k.2).2
       else 4 * singularRead A (coordinate k.2).1 (coordinate k.2).2) := by
  have baseline : singularRead A = ∑ j : Fin 9, (coordinateVector A j) • singularRead (unitFrame j) := by
    conv_lhs => rw [← unit_expansion A]
    change readLinear _ = _
    rw [map_sum]
    simp
    rfl
  have continuation :
      singularRead (R * A) = ∑ j : Fin 9, (coordinateVector A j) • singularRead (R * unitFrame j) := by
    conv_lhs => rw [← unit_expansion A, Matrix.mul_sum]
    change readLinear _ = _
    rw [map_sum]
    simp
    rfl
  obtain ⟨useContinuation,k⟩ := k
  cases useContinuation
  · change (jointCoefficients R *ᵥ coordinateVector A) (false,k) =
      4 * singularRead A (coordinate k).1 (coordinate k).2
    rw [baseline]
    simp only [Matrix.mulVec, dotProduct, jointCoefficients, Bool.false_eq_true, ite_false,
      scaled_read_eq, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)
  · change (jointCoefficients R *ᵥ coordinateVector A) (true,k) =
      4 * singularRead (R * A) (coordinate k).1 (coordinate k).2
    rw [continuation]
    simp only [Matrix.mulVec, dotProduct, jointCoefficients, ite_true,
      scaled_read_eq, Matrix.sum_apply, Matrix.smul_apply, smul_eq_mul, Finset.mul_sum]
    exact Finset.sum_congr rfl (fun _ _ => by ring)

def frameEnergy (A : Frame) : ℝ := ∑ i, ∑ j, A i j ^ 2

def jointEnergy (R A : Frame) : ℝ :=
  frameEnergy (singularRead A) + frameEnergy (singularRead (R * A))

private theorem coordinate_preserves_energy (A : Frame) :
    coordinateVector A ⬝ᵥ coordinateVector A = frameEnergy A := by
  have decomp : frameEnergy A = ∑ ij : Axis × Axis, A ij.1 ij.2 ^ 2 := by
    rw [Fintype.sum_prod_type]
    rfl
  rw [decomp, dotProduct]
  simp_rw [coordinateVector, ← sq]
  exact cellOrder.sum_comp (fun ij => A ij.1 ij.2 ^ 2)

theorem scaled_normal_reads_joint_energy (R A : Frame) :
    coordinateVector A ⬝ᵥ (scaledNormal R *ᵥ coordinateVector A) = 16 * jointEnergy R A := by
  rw [scaled_normal_is_gram, ← Matrix.mulVec_mulVec, Matrix.dotProduct_transpose_mulVec,
    dotProduct, Fintype.sum_prod_type]
  simp_rw [coefficients_read_actual_frames]
  have unpack (B : Frame) :
      (∑ k : Fin 9, (4 * singularRead B (coordinate k).1 (coordinate k).2) *
        (4 * singularRead B (coordinate k).1 (coordinate k).2)) = 16 * frameEnergy (singularRead B) := by
    have paired : frameEnergy (singularRead B) = ∑ ij : Axis × Axis, singularRead B ij.1 ij.2 ^ 2 := by
      rw [Fintype.sum_prod_type]
      rfl
    rw [paired]
    calc
      _ = ∑ ij : Axis × Axis, (4 * singularRead B ij.1 ij.2) * (4 * singularRead B ij.1 ij.2) :=
        cellOrder.sum_comp (fun ij => (4 * singularRead B ij.1 ij.2) * (4 * singularRead B ij.1 ij.2))
      _ = _ := by
        rw [Finset.mul_sum]
        exact Finset.sum_congr rfl (fun _ _ => by ring)
  rw [Fintype.sum_bool]
  simp only [Bool.false_eq_true, ite_false, ite_true]
  rw [unpack, unpack, jointEnergy]
  ring

private theorem every_coordinate_vector (v : Fin 9 → ℝ) : ∃ A, coordinateVector A = v := by
  let A : Frame := fun i j => v (cellOrder.symm (i, j))
  refine ⟨A, ?_⟩
  funext i
  change v (cellOrder.symm (cellOrder i)) = v i
  rw [cellOrder.symm_apply_apply]

def normalizedEnergies (R : Frame) : Set ℝ :=
  {e | ∃ A : Frame, frameEnergy A = 1 ∧ e = 16 * jointEnergy R A}

theorem normalized_energies_eq_gram (R : Frame) :
    normalizedEnergies R = unitEnergies (scaledNormal R) := by
  ext q
  constructor
  · rintro ⟨A,norm,eq⟩
    exact ⟨coordinateVector A, (coordinate_preserves_energy A).trans norm,
      eq.trans (scaled_normal_reads_joint_energy R A).symm⟩
  · rintro ⟨v,norm,eq⟩
    obtain ⟨A,rfl⟩ := every_coordinate_vector v
    exact ⟨A, (coordinate_preserves_energy A).symm.trans norm,
      eq.trans (scaled_normal_reads_joint_energy R A)⟩

private theorem scaled_normal_hermitian (R : Frame) : (scaledNormal R).IsHermitian := by
  rw [scaled_normal_is_gram]
  change ((jointCoefficients R)ᵀ * jointCoefficients R)ᴴ = _
  rw [Matrix.conjTranspose_eq_transpose_of_trivial, transpose_mul, transpose_transpose]

theorem quarter_normalized_energy_extrema :
    IsLeast (normalizedEnergies quarterTurn) 1 ∧ IsGreatest (normalizedEnergies quarterTurn) quarterHigh := by
  rw [normalized_energies_eq_gram]
  exact gram_energy_extrema (scaled_normal_hermitian _) quarter_scaled_spectrum_extrema.1
    quarter_scaled_spectrum_extrema.2

theorem third_normalized_energy_extrema :
    IsLeast (normalizedEnergies thirdTurn) thirdLow ∧ IsGreatest (normalizedEnergies thirdTurn) thirdHigh := by
  rw [normalized_energies_eq_gram]
  exact gram_energy_extrema (scaled_normal_hermitian _) third_scaled_spectrum_extrema.1
    third_scaled_spectrum_extrema.2

def frobeniusConditionSquared (R : Frame) : ℝ :=
  sSup (normalizedEnergies R) / sInf (normalizedEnergies R)

theorem quarter_condition_squared :
    frobeniusConditionSquared quarterTurn = (27 + Real.sqrt 409) / 2 := by
  rw [frobeniusConditionSquared, quarter_normalized_energy_extrema.1.csInf_eq,
    quarter_normalized_energy_extrema.2.csSup_eq, div_one]
  rfl

theorem third_condition_squared :
    frobeniusConditionSquared thirdTurn =
      8 * (11 + Real.sqrt 57) / (28 - 4 * Real.sqrt 33) := by
  rw [frobeniusConditionSquared, third_normalized_energy_extrema.1.csInf_eq,
    third_normalized_energy_extrema.2.csSup_eq]
  exact quarter_condition_less_than_third.2.2

theorem quarter_strictly_better :
    frobeniusConditionSquared quarterTurn < frobeniusConditionSquared thirdTurn := by
  rw [frobeniusConditionSquared, quarter_normalized_energy_extrema.1.csInf_eq,
    quarter_normalized_energy_extrema.2.csSup_eq, div_one, frobeniusConditionSquared,
    third_normalized_energy_extrema.1.csInf_eq, third_normalized_energy_extrema.2.csSup_eq]
  exact quarter_condition_less_than_third.2.1

end D5.S3.Geometry.UnitQuaternions.Holonomy.SingularTangentContinuation.Conditioning
