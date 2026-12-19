/- GID: D5/S3/Combinatorics/NonBacktracking/Tricyclic/CoreInverse
   generality: S
   mirror-B: D5/B/S3/Combinatorics/NonBacktracking/Tricyclic/CoreInverse
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.LinearAlgebra.Matrix.NonsingularInverse]
   utility: none
   digest: Exact inverse and resistance-coefficient certificates for the tricyclic cores. -/

import D5.S3.Combinatorics.NonBacktracking.Tricyclic.Core
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Eval

/-! The inverse certificates use Gauss–Jordan elimination over the rationals. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.NonBacktracking.Tricyclic

open scoped BigOperators

/-- Gauss–Jordan elimination proposes a rational right inverse. The matrix product below
certifies the output, including the success of all pivot choices on the listed inputs. -/
private def inverseCandidate (c : Core) : Array (Array ℚ) := Id.run do
  let n := 2 * (endpoints c).size
  let mut left := (List.finRange n).toArray.map fun i =>
    (List.finRange n).toArray.map fun j => fundamental c i j
  let mut right := Array.ofFn (n := n) fun i =>
    Array.ofFn (n := n) fun j => if i = j then (1 : ℚ) else 0
  for i in [:n] do
    let some k := (List.range' i (n - i)).find? (fun k => (left[k]!)[i]! ≠ 0) | return #[]
    let leftRow := left[k]!
    let rightRow := right[k]!
    left := left.set! k left[i]!
    right := right.set! k right[i]!
    let pivot := leftRow[i]!
    let leftPivot := leftRow.map (· / pivot)
    let rightPivot := rightRow.map (· / pivot)
    left := left.set! i leftPivot
    right := right.set! i rightPivot
    for j in [:n] do
      if j ≠ i then
        let scale := (left[j]!)[i]!
        left := left.set! j (left[j]!.zipWith (fun a b => a - scale * b) leftPivot)
        right := right.set! j (right[j]!.zipWith (fun a b => a - scale * b) rightPivot)
  return right

-- Elaboration computes the candidate once. The theorems below check the resulting rational data.
private def inverseData : Array (Array (Array ℚ)) :=
  eval% (Array.ofFn inverseCandidate)

def inverseWitness (c : Core) : Matrix (Dart c) (Dart c) ℚ :=
  fun i j => ((inverseData[c.val]!)[i.val]!)[j.val]!

set_option maxRecDepth 10000 in
theorem fundamental_mul_inverseWitness (c : Core) :
    fundamental c * inverseWitness c = 1 := by
  fin_cases c <;> decide +kernel

/-- The proposed matrix is the actual nonsingular inverse over the rationals. -/
theorem inverseWitness_eq (c : Core) : inverseWitness c = (fundamental c)⁻¹ :=
  (Matrix.inv_eq_right_inv (fundamental_mul_inverseWitness c)).symm

def resistance {ι : Type*} {R : Type*} [Add R] [Sub R] (Z : Matrix ι ι R) (i j : ι) : R :=
  Z i i + Z j j - Z i j - Z j i

set_option maxRecDepth 10000 in
theorem diagonal_resistance (c : Core) (e : Edge c) :
    A c e = 1 + resistance (inverseWitness c) (dart c e 0) (dart c e 1) := by
  revert e
  fin_cases c <;> decide +kernel

set_option maxRecDepth 10000 in
theorem offDiagonal_resistance (c : Core) (e f : Edge c) (hne : e ≠ f) :
    B c e f = ∑ o : Fin 2, ∑ p : Fin 2, resistance (inverseWitness c) (dart c e o) (dart c f p) := by
  revert e f
  fin_cases c <;> decide +kernel

end D5.S3.Combinatorics.NonBacktracking.Tricyclic
