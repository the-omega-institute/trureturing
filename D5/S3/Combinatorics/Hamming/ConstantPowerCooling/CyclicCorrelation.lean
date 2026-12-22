/- GID: D5/S3/Combinatorics/Hamming/ConstantPowerCooling/CyclicCorrelation
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Hamming/ConstantPowerCooling/CyclicCorrelation
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: []
   utility: none
   digest: Encode seven cyclic intersection counts by a modular dot product. -/

import Mathlib.Data.Nat.ModEq

/-! Each column lists the offsets of two rows. Ordered pairs with difference t
count the intersections after translating the second row by t. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace CPECCBridge.Biplane.CyclicCorrelation

abbrev Cell := List (Fin 7)
abbrev Columns := List (Cell × Cell)

def code (f : Fin 7 → Nat) : Cell → Nat
  | [] => 0
  | x :: xs => f x + code f xs

def forward (x : Fin 7) : Nat := 16 ^ x.val
def backward (x : Fin 7) : Nat := forward (-x)

def dot : Columns → Nat
  | [] => 0
  | (a,b) :: cs => code forward a * code backward b + dot cs

def diffs (cs : Columns) : Cell :=
  cs.flatMap fun c => c.1.flatMap fun x => c.2.map fun y => x - y

private theorem append (xs ys : Cell) :
    code forward (xs ++ ys) = code forward xs + code forward ys := by
  induction xs with
  | nil => simp [code]
  | cons x xs ih => simp [code, ih, Nat.add_assoc]

private theorem one (x : Fin 7) (ys : Cell) :
    forward x * code backward ys ≡ code forward (ys.map fun y => x - y) [MOD 268435455] := by
  have atom : ∀ a b : Fin 7, forward a * backward b ≡ forward (a-b) [MOD 268435455] := by
    decide +kernel
  induction ys with
  | nil => simp [code, Nat.ModEq]
  | cons y ys ih =>
    simp only [code, Nat.mul_add, List.map_cons]
    exact (atom x y).add ih

private theorem column (xs ys : Cell) :
    code forward xs * code backward ys ≡
      code forward (xs.flatMap fun x => ys.map fun y => x - y) [MOD 268435455] := by
  induction xs with
  | nil => simp [code, Nat.ModEq]
  | cons x xs ih =>
    simp only [code, Nat.add_mul, List.flatMap_cons, append]
    exact (one x ys).add ih

private theorem fold (cs : Columns) :
    dot cs ≡ code forward (diffs cs) [MOD 268435455] := by
  induction cs with
  | nil => exact Nat.ModEq.refl _
  | cons c cs ih =>
    rcases c with ⟨a,b⟩
    simp only [dot, diffs, List.flatMap_cons, append]
    exact (column a b).add ih

def digits (f : Fin 7 → Nat) : Nat :=
  f 0 + 16 * f 1 + 256 * f 2 + 4096 * f 3 + 65536 * f 4 +
    1048576 * f 5 + 16777216 * f 6

def hits (xs : Cell) (t : Fin 7) := xs.count t

private theorem expand (xs : Cell) : code forward xs = digits (hits xs) := by
  induction xs with
  | nil => simp [code, digits, hits]
  | cons x xs ih =>
    have atom : ∀ a : Fin 7, forward a = digits (hits [a]) := by decide +kernel
    rw [code,ih,atom x]
    simp only [digits, hits, List.count_cons, List.count_nil]
    omega

private theorem decode (f : Fin 7 → Nat) (h : ∀ t, f t ≤ 14) :
    digits f % 268435455 = 35791394 ↔ ∀ t, f t = 2 := by
  have a := h 0
  have b := h 1
  have c := h 2
  have d := h 3
  have e := h 4
  have g := h 5
  have k := h 6
  have small : digits f < 268435455 := by unfold digits; omega
  rw [Nat.mod_eq_of_lt small]
  constructor
  · intro eq t
    unfold digits at eq
    have z6 : f 6 = 2 := by omega
    have z5 : f 5 = 2 := by omega
    have z4 : f 4 = 2 := by omega
    have z3 : f 3 = 2 := by omega
    have z2 : f 2 = 2 := by omega
    have z1 : f 1 = 2 := by omega
    have z0 : f 0 = 2 := by omega
    have cases7 : ∀ i : Fin 7, i = 0 ∨ i = 1 ∨ i = 2 ∨ i = 3 ∨ i = 4 ∨ i = 5 ∨ i = 6 := by
      decide
    rcases cases7 t with rfl|rfl|rfl|rfl|rfl|rfl|rfl <;> omega
  · intro u
    simp [digits, u]

theorem correlation_test (cs : Columns) :
    (∀ t, hits (diffs cs) t = 2) ↔
      dot cs % 268435455 = 35791394 ∧ ∀ t, hits (diffs cs) t ≤ 14 := by
  have eq : dot cs % 268435455 = code forward (diffs cs) % 268435455 := fold cs
  rw [eq, expand]
  constructor
  · intro h
    have bound : ∀ t, hits (diffs cs) t ≤ 14 := fun t => by rw [h]; decide
    exact ⟨(decode _ bound).mpr h,bound⟩
  · rintro ⟨test,bound⟩
    exact (decode _ bound).mp test

end CPECCBridge.Biplane.CyclicCorrelation
