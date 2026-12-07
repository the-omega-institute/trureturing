/- GID: D5/S3/Combinatorics/FacialRandomEmbeddings/LiteralDiamondCapTrace
   generality: I
   mirror-B: D5/B/S3/Combinatorics/FacialRandomEmbeddings/LiteralDiamondCapTrace
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact weighted four-state cap transfer and a sharp recurrence certificate. -/

import D5.S3.Combinatorics.FacialRandomEmbeddings.LiteralDiamondConnectorTransfer
import Mathlib.LinearAlgebra.Matrix.Trace
import Mathlib.LinearAlgebra.Matrix.Notation
import Mathlib.Tactic.LinearCombination

/-! Exact weighted cap transfer on the original directed diamond sampler. -/

open Matrix
namespace DiamondFourCap
open DiamondLiteralPartition
open D5.S3.Combinatorics.FacialRandomEmbeddings.MarkedDiamondContraction.DiamondDirected
set_option maxRecDepth 125000
set_option maxHeartbeats 30000000
set_option maxSynthPendingDepth 10

/-- Erase a transfer label only through a genuine rectangular factorization. -/
private theorem trace_factorization {R I J : Type*} [CommSemiring R]
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (A : Matrix I J R) (B : Matrix J I R) (k : Nat) :
    ((A * B) ^ (k+1)).trace = ((B * A) ^ (k+1)).trace := by
  have aux (n : Nat) : (A * B)^n * A = A * (B * A)^n := by
    induction n with
    | zero => simp
    | succ n ih =>
      rw [pow_succ, pow_succ]
      calc
        ((A * B)^n * (A * B)) * A = ((A * B)^n * A) * (B * A) := by
          simp only [Matrix.mul_assoc]
        _ = A * ((B * A)^n * (B * A)) := by rw [ih, Matrix.mul_assoc]
  calc
    ((A * B)^(k+1)).trace = (((A * B)^k * A) * B).trace := by
      rw [pow_succ, Matrix.mul_assoc]
    _ = (B * ((A * B)^k * A)).trace := Matrix.trace_mul_comm _ _
    _ = ((B * A)^(k+1)).trace := by rw [aux, ← Matrix.mul_assoc, pow_succ']

/-- A shape-specific version: the incoming state only remembers the previous outgoing type. -/
private theorem trace_erase {R I J : Type*} [CommSemiring R]
    [Fintype I] [Fintype J] [DecidableEq I] [DecidableEq J]
    (r : I → J) (K : J → I → R) (k : Nat) :
    ((Matrix.of (fun i j => K (r i) j) : Matrix I I R) ^ (k+1)).trace =
    ((Matrix.of (fun i j => ∑ c : I, if r c = j then K i c else 0) :
      Matrix J J R) ^ (k+1)).trace := by
  let A : Matrix I J R := Matrix.of (fun i j => if r i = j then 1 else 0)
  let B : Matrix J I R := Matrix.of K
  have hAB : A * B = Matrix.of (fun i j => K (r i) j) := by
    ext i j
    simp [Matrix.mul_apply, A, B]
  have hBA : B * A = Matrix.of (fun i j => ∑ c : I, if r c = j then K i c else 0) := by
    ext i j
    simp [Matrix.mul_apply, A, B, mul_ite]
  rw [← hAB, ← hBA]
  exact trace_factorization A B k

/-- Count raw flags visited starting at a normalized entry. -/
def followCap (w : Fin 64) : Nat → Fin 24 → Nat
  | 0, _ => 1
  | n+1, j => if hj : j.val < 20 then 1 + followCap w n (advance (mask w) ⟨j.val, hj⟩)
    else 1

def pathLength (w : Fin 64) (i : Fin 4) : Nat :=
  followCap w 24 (cornerChart (port (twistNormalized w i)))

def isCap (w : Fin 64) : Bool := returnType w == 2

def capLength (i : Fin 4) : Nat := ![4,5,7,8] i

def capIndex (n : Nat) : Fin 4 :=
  if n = 4 then 0 else if n = 5 then 1 else if n = 7 then 2 else 3

def capRight (w : Fin 64) : Fin 4 := capIndex (pathLength w 2)

theorem literal_cap_lengths :
    ∀ w : Fin 64, isCap w = true →
      capLength (capIndex (pathLength w 0)) = pathLength w 0 ∧
      capLength (capRight w) = pathLength w 2 := by decide

def multiplicities : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of (fun i j => ↑((Finset.univ.filter fun w : Fin 64 =>
    isCap w = true ∧ pathLength w 0 = capLength i ∧ capRight w = j).card))

theorem literal_cap_table : multiplicities =
    !![2,2,0,4; 2,0,2,0; 0,2,0,0; 4,0,0,0] := by decide

def atCap {R : Type*} [CommSemiring R] (weight : Fin 64 → R)
    (K : Nat → Nat → R) (i : Fin 4) (w : Fin 64) : R :=
  if isCap w then weight w * K (capLength i) (pathLength w 0) else 0

/-- Inactive through labels have zero destination columns, so adding them
does not affect any positive trace power. The left length and every
destination-specific weight stay inside the same sum. -/
theorem literal_weighted_cap_trace {R : Type*} [CommSemiring R]
    (weight : Fin 64 → R) (K : Nat → Nat → R) (k : Nat) :
    ((Matrix.of (fun u w => atCap weight K (capRight u) w) : Matrix (Fin 64) (Fin 64) R) ^
       (k+1)).trace =
    ((Matrix.of (fun i j => ∑ w : Fin 64, if capRight w = j then atCap weight K i w else 0) :
       Matrix (Fin 4) (Fin 4) R) ^ (k+1)).trace :=
  trace_erase capRight (atCap weight K) k

def A : Matrix (Fin 4) (Fin 4) ℤ :=
  !![8,4,2,4; 4,4,2,4; 4,2,2,4; 2,2,0,4]

def cutoff : Matrix (Fin 4) (Fin 4) ℤ :=
  Matrix.of (fun i j => if capLength i + capLength j ≤ 12 then 1 else 0)

theorem cutoff_factors : cutoff * multiplicities = A := by decide

def counts (n : Nat) : ℤ := (A^n).trace

theorem first_counts : (List.range 7).map (fun n => counts (n+5)) =
    [439968,5915264,79544448,1069702912,14385337344,193453964288,2601569052672] := by decide

/-- The finite certificate is a matrix relation, not a fit to seven counts. -/
theorem matrix_recurrence :
    A^4 - 18 • A^3 + 68 • A^2 - 96 • A + 64 • (1 : Matrix (Fin 4) (Fin 4) ℤ) = 0 := by decide

def thresholdKernel (a b : Nat) : ℤ := if a+b ≤ 12 then 1 else 0

theorem cutoff_compressed :
    (Matrix.of (fun i j => ∑ w : Fin 64, if capRight w = j then
      atCap (fun _ => (1 : ℤ)) thresholdKernel i w else 0) : Matrix (Fin 4) (Fin 4) ℤ) =
      A := by decide

theorem literal_threshold_trace (k : Nat) :
    ((Matrix.of (fun u w => atCap (fun _ => (1 : ℤ)) thresholdKernel (capRight u) w) :
      Matrix (Fin 64) (Fin 64) ℤ) ^ (k+1)).trace = counts (k+1) := by
  rw [literal_weighted_cap_trace, cutoff_compressed]
  rfl

theorem four_lag (n : Nat) :
    counts (n+4) - (18 : ℤ) * counts (n+3) + 68 * counts (n+2) -
      96 * counts (n+1) + 64 * counts n = 0 := by
  have h := congrArg (fun M : Matrix (Fin 4) (Fin 4) ℤ => (A^n * M).trace) matrix_recurrence
  simp only [mul_add, mul_sub, Matrix.mul_smul, ← pow_add, mul_one, mul_zero,
    Matrix.trace_add, Matrix.trace_sub, Matrix.trace_smul, Matrix.trace_zero] at h
  rw [← pow_succ] at h
  simpa only [nsmul_eq_mul, Nat.cast_ofNat, counts] using h

theorem v5 : counts 5 = 439968 := by decide
theorem v6 : counts 6 = 5915264 := by decide
theorem v7 : counts 7 = 79544448 := by decide
theorem v8 : counts 8 = 1069702912 := by decide
theorem v9 : counts 9 = 14385337344 := by decide
theorem v10 : counts 10 = 193453964288 := by decide
theorem v11 : counts 11 = 2601569052672 := by decide

/-- The actual four first recurrence equations have no monic relation of
degree at most three. Lower degrees are included by shifting the tail. -/
theorem no_three_lag (a b c : ℚ)
    (h0 : (counts 8 : ℚ) = a * counts 5 + b * counts 6 + c * counts 7)
    (h1 : (counts 9 : ℚ) = a * counts 6 + b * counts 7 + c * counts 8)
    (h2 : (counts 10 : ℚ) = a * counts 7 + b * counts 8 + c * counts 9)
    (h3 : (counts 11 : ℚ) = a * counts 8 + b * counts 9 + c * counts 10) : False := by
  simp only [v5,v6,v7,v8,v9,v10,v11, Int.cast_ofNat] at h0 h1 h2 h3
  have e : (175429279234916352 : ℚ) = 0 := by
    linear_combination -1605606951616512 * h0 + 2005728252395520 * h1
      - 625149669801984 * h2 + 36055982014464 * h3
  exact (by decide : (175429279234916352 : ℚ) ≠ 0) e

#print axioms literal_cap_lengths
#print axioms literal_cap_table
#print axioms literal_weighted_cap_trace
#print axioms cutoff_factors
#print axioms literal_threshold_trace
#print axioms four_lag
#print axioms first_counts
#print axioms matrix_recurrence
#print axioms no_three_lag
end DiamondFourCap
