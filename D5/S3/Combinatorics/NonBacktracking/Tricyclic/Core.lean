/- GID: D5/S3/Combinatorics/NonBacktracking/Tricyclic/Core
   generality: G
   mirror-B: D5/B/S3/Combinatorics/NonBacktracking/Tricyclic/Core
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Matrix.Mul, mathlib/module/Mathlib.LinearAlgebra.Matrix.NonsingularInverse]
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/NonBacktracking/Tricyclic/DartQuadratic.quadratic_eq_dart_resistance; instance=D5/S3/Combinatorics/NonBacktracking/Tricyclic/Core.diagonal_resistance
   digest: The fifteen tricyclic core rows and kernel-checked inverse and resistance coefficients. -/

import Mathlib.Data.Matrix.Mul
import Mathlib.Tactic
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.Tactic.Eval

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.NonBacktracking.Tricyclic

open scoped BigOperators

/-- Zero-based indices for the fifteen tricyclic cores. Parallel edges occupy separate slots. -/
abbrev Core := Fin 15

def endpoints (c : Core) : Array (Fin 4 × Fin 4) :=
  match c.val with
  | 0 => #[(0, 0), (0, 0), (0, 0)]
  | 1 => #[(0, 0), (0, 0), (0, 1), (1, 1)]
  | 2 => #[(0, 0), (0, 1), (0, 1), (0, 1)]
  | 3 => #[(0, 0), (0, 1), (0, 1), (1, 1)]
  | 4 => #[(0, 1), (0, 1), (0, 1), (0, 1)]
  | 5 => #[(0, 0), (0, 1), (0, 1), (1, 2), (2, 2)]
  | 6 => #[(0, 0), (0, 1), (0, 2), (1, 1), (2, 2)]
  | 7 => #[(0, 0), (0, 1), (0, 2), (1, 2), (1, 2)]
  | 8 => #[(0, 0), (0, 1), (1, 2), (1, 2), (1, 2)]
  | 9 => #[(0, 1), (0, 1), (0, 2), (0, 2), (1, 2)]
  | 10 => #[(0, 0), (0, 1), (1, 2), (1, 2), (2, 3), (3, 3)]
  | 11 => #[(0, 0), (0, 1), (1, 2), (1, 3), (2, 2), (3, 3)]
  | 12 => #[(0, 0), (0, 1), (1, 2), (1, 3), (2, 3), (2, 3)]
  | 13 => #[(0, 1), (0, 1), (0, 2), (1, 3), (2, 3), (2, 3)]
  | _ => #[(0, 1), (0, 2), (0, 3), (1, 2), (1, 3), (2, 3)]

abbrev Edge (c : Core) := Fin (endpoints c).size

abbrev Dart (c : Core) := Fin (2 * (endpoints c).size)

def ends (c : Core) (e : Edge c) : Fin 4 × Fin 4 := (endpoints c)[e]

def dart (c : Core) (e : Edge c) (o : Fin 2) : Dart c :=
  ⟨2 * e.val + o.val, by omega⟩

def dartEdge (c : Core) (a : Dart c) : Edge c := ⟨a.val / 2, by omega⟩

def orientation (c : Core) (a : Dart c) : Fin 2 := ⟨a.val % 2, by omega⟩

/-- The two darts of a loop are distinct and are reversed into one another. -/
def dartEquiv (c : Core) : Edge c × Fin 2 ≃ Dart c where
  toFun eo := dart c eo.1 eo.2
  invFun a := (dartEdge c a, orientation c a)
  left_inv := by
    intro ⟨e, o⟩
    apply Prod.ext <;> apply Fin.ext
    · change (2 * e.val + o.val) / 2 = e.val
      omega
    · change (2 * e.val + o.val) % 2 = o.val
      omega
  right_inv := by
    intro a
    apply Fin.ext
    change 2 * (a.val / 2) + a.val % 2 = a.val
    omega

def reverse (c : Core) (a : Dart c) : Dart c :=
  dart c (dartEdge c a) (1 - orientation c a)

def tail (c : Core) (a : Dart c) : Fin 4 :=
  if orientation c a = 0 then (ends c (dartEdge c a)).1 else (ends c (dartEdge c a)).2

def head (c : Core) (a : Dart c) : Fin 4 := tail c (reverse c a)

def dartLength (c : Core) (x : Edge c → ℕ) (a : Dart c) : ℕ := x (dartEdge c a)

def degree (c : Core) (v : Fin 4) : ℕ :=
  (Finset.univ.filter (fun a : Dart c => tail c a = v)).card

/-- The transition at the head of a core dart, with its reverse excluded. -/
def transition (c : Core) : Matrix (Dart c) (Dart c) ℚ := fun a b =>
  if head c a = tail c b ∧ b ≠ reverse c a then 1 / ((degree c (head c a) : ℚ) - 1) else 0

def fundamental (c : Core) : Matrix (Dart c) (Dart c) ℚ :=
  1 - transition c + Matrix.of (fun _ _ => (1 : ℚ) / (2 * (endpoints c).size : ℕ))

/-- The minimum allowed length after placing a possible unit edge first in each parallel class. -/
def base (c : Core) (e : Edge c) : ℕ :=
  if (ends c e).1 = (ends c e).2 then 3
  else if (List.range e.val).any (fun j => (endpoints c)[j]? == some (ends c e)) then 2
  else 1

def diagonalCoefficients (c : Core) : Array ℚ :=
  match c.val with
  | 0 => #[7/2, 7/2, 7/2]
  | 1 => #[11/3, 11/3, 2, 5]
  | 2 => #[11/3, 24/7, 24/7, 24/7]
  | 3 => #[4, 3, 3, 4]
  | 4 => #[7/2, 7/2, 7/2, 7/2]
  | 5 => #[4, 16/5, 16/5, 2, 5]
  | 6 => #[4, 2, 2, 5, 5]
  | 7 => #[4, 3, 3, 15/4, 15/4]
  | 8 => #[5, 2, 18/5, 18/5, 18/5]
  | 9 => #[53/15, 53/15, 53/15, 53/15, 10/3]
  | 10 => #[5, 2, 7/2, 7/2, 2, 5]
  | 11 => #[5, 2, 2, 2, 5, 5]
  | 12 => #[5, 2, 16/5, 16/5, 19/5, 19/5]
  | 13 => #[15/4, 15/4, 3, 3, 15/4, 15/4]
  | _ => #[7/2, 7/2, 7/2, 7/2, 7/2, 7/2]

def pairCoefficients (c : Core) : Array ℚ :=
  match c.val with
  | 0 => #[25/3, 25/3, 25/3]
  | 1 => #[128/15, 112/15, 172/15, 112/15, 172/15, 8]
  | 2 => #[176/21, 176/21, 176/21, 54/7, 54/7, 54/7]
  | 3 => #[33/4, 33/4, 10, 7, 33/4, 33/4]
  | 4 => #[8, 8, 8, 8, 8, 8]
  | 5 => #[42/5, 42/5, 8, 12, 36/5, 32/5, 52/5, 32/5, 52/5, 8]
  | 6 => #[15/2, 15/2, 23/2, 23/2, 6, 8, 10, 10, 8, 14]
  | 7 => #[33/4, 33/4, 113/12, 113/12, 7, 23/3, 23/3, 23/3, 23/3, 49/6]
  | 8 => #[8, 56/5, 56/5, 56/5, 36/5, 36/5, 36/5, 8, 8, 8]
  | 9 => #[118/15, 122/15, 122/15, 116/15, 122/15, 122/15, 116/15, 118/15, 116/15, 116/15]
  | 10 => #[8, 32/3, 32/3, 10, 14, 20/3, 20/3, 6, 10, 23/3, 20/3, 32/3, 20/3, 32/3, 8]
  | 11 => #[8, 28/3, 28/3, 40/3, 40/3, 16/3, 16/3, 28/3, 28/3, 16/3, 8, 28/3, 28/3, 8, 40/3]
  | 12 => #[8, 52/5, 52/5, 172/15, 172/15, 32/5, 32/5, 112/15, 112/15, 36/5, 118/15, 118/15, 118/15, 118/15, 124/15]
  | 13 => #[49/6, 23/3, 23/3, 53/6, 53/6, 23/3, 23/3, 53/6, 53/6, 7, 23/3, 23/3, 23/3, 23/3, 49/6]
  | _ => #[47/6, 47/6, 47/6, 47/6, 8, 47/6, 47/6, 8, 47/6, 8, 47/6, 47/6, 47/6, 47/6, 47/6]

def A (c : Core) (e : Edge c) : ℚ := (diagonalCoefficients c)[e.val]?.getD 0

/-- The strict upper triangle is indexed in lexicographic edge-pair order. -/
def B (c : Core) (e f : Edge c) : ℚ :=
  let i := min e.val f.val
  let j := max e.val f.val
  (pairCoefficients c)[i * (2 * (endpoints c).size - i - 1) / 2 + (j - i - 1)]?.getD 0

def coefficient (c : Core) (e f : Edge c) : ℚ := if e = f then 2 * A c e else B c e f

/-- The homogeneous numerator in the directed-edge Kemeny formula, after adding one half. -/
def W (c : Core) (x : Edge c → ℚ) : ℚ :=
  (∑ e, ∑ f, coefficient c e f * x e * x f) / 2


def hub : Core := 11

def total (c : Core) (x : Edge c → ℕ) : ℕ := ∑ e, x e

def baseTotal (c : Core) : ℕ := total c (base c)

def lengthValue (c : Core) (x : Edge c → ℕ) : ℚ := W c (fun e => x e)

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

set_option maxRecDepth 10000 in
/-- Exchanging two parallel edge slots preserves every quadratic coefficient. -/
theorem parallel_swap_coefficient (c : Core) (e f i j : Edge c)
    (h : ends c e = ends c f) :
    coefficient c (Equiv.swap e f i) (Equiv.swap e f j) = coefficient c i j := by
  revert e f i j
  fin_cases c <;> decide +kernel

end D5.S3.Combinatorics.NonBacktracking.Tricyclic
