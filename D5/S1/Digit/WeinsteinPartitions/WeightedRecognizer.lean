/- GID: D5/S1/Digit/WeinsteinPartitions/WeightedRecognizer
   generality: I
   mirror-B: D5/B/S1/Digit/WeinsteinPartitions/WeightedRecognizer
   mirror-E: none(waiver:exact-finite-state-arithmetic)
   anchors: [mathlib/module/Mathlib.Data.Nat.Fib.Basic]
   utility: none
   digest: Berstel recognition and its weighted readout balance input counts by the number of ones modulo three. -/

import Mathlib.Data.List.Chain
import Mathlib.Data.Nat.Fib.Basic
import Mathlib.Tactic.NormNum
import Lean.Elab.Tactic.Omega
import Lean

/-!
# Berstel recognition for finite Fibonacci sums

Words are read most-significant bit first. At offset `shift`, the last bit
carries weight `Nat.fib (shift + 2)`.
-/

namespace WeinsteinBerstel

inductive State
  | A | B | C | D
  deriving DecidableEq

/-- The entries of the Berstel table, with omitted transitions rejecting. -/
def step : State → Bool → Bool → Option State
  | .A, false, false => some .A
  | .A, false, true  => some .B
  | .A, true,  true  => some .D
  | .B, true,  false => some .C
  | .C, false, false => some .B
  | .C, true,  false => some .A
  | .C, true,  true  => some .B
  | .D, false, false => some .A
  | _,  _,     _     => none

/-- Recognition from a given state, starting with the two leftmost bits. -/
def AcceptsFrom : State → List Bool → List Bool → Prop
  | state, [], [] => state = .A ∨ state = .D
  | state, x :: xs, y :: ys =>
      match step state x y with
      | some next => AcceptsFrom next xs ys
      | none => False
  | _, _, _ => False

/-- The finite sum of the weights at positions occupied by ones. -/
def value (shift : ℕ) : List Bool → ℕ
  | [] => 0
  | x :: xs => (if x then Nat.fib (shift + xs.length + 2) else 0) + value shift xs

/-- Each adjacent pair contains a zero. -/
def Canonical (ys : List Bool) : Prop :=
  ys.IsChain (fun a b => a = false ∨ b = false)

private def CanonicalFrom (previous : Bool) (ys : List Bool) : Prop :=
  Canonical (previous :: ys)

private theorem canonicalFrom_cons {previous y : Bool} {ys : List Bool} :
    CanonicalFrom previous (y :: ys) ↔
      (previous = false ∨ y = false) ∧ CanonicalFrom y ys :=
  List.isChain_cons_cons

private theorem canonicalFrom_false_iff (ys : List Bool) :
    CanonicalFrom false ys ↔ Canonical ys := by
  cases ys with
  | nil => exact ⟨fun _ => List.IsChain.nil, fun _ => List.IsChain.singleton _⟩
  | cons y ys =>
      exact ⟨fun h => (canonicalFrom_cons.mp h).2,
        fun h => canonicalFrom_cons.mpr ⟨Or.inl rfl, h⟩⟩

/-- A suffix below position `k = shift + xs.length + 2` has value less than `F_(k+1)`. -/
private theorem input_suffix_lt (shift : ℕ) (xs : List Bool) :
    value shift xs < Nat.fib (shift + xs.length + 3) := by
  induction xs with
  | nil =>
      change 0 < Nat.fib (shift + 3)
      exact Nat.fib_pos.mpr (by omega)
  | cons x xs ih =>
      have hrec : Nat.fib (shift + xs.length + 4) =
          Nat.fib (shift + xs.length + 2) + Nat.fib (shift + xs.length + 3) :=
        Nat.fib_add_two (n := shift + xs.length + 2)
      simp only [List.length_cons]
      rw [← Nat.add_assoc shift xs.length 1, Nat.add_assoc (shift + xs.length) 1 3]
      cases x <;> simp [value] <;> omega

-- A preceding one forces the leading weight of a nonempty suffix to be unused.
private theorem canonicalFrom_suffix_lt (shift : ℕ) (ys : List Bool) :
    ∀ previous, CanonicalFrom previous ys →
      value shift ys < Nat.fib (shift + ys.length + (if previous then 1 else 2)) := by
  induction ys with
  | nil =>
      intro previous _
      cases previous
      · change 0 < Nat.fib (shift + 2)
        exact Nat.fib_pos.mpr (by omega)
      · change 0 < Nat.fib (shift + 1)
        exact Nat.fib_pos.mpr (by omega)
  | cons y ys ih =>
      intro previous hy
      obtain ⟨hpair, htail⟩ := canonicalFrom_cons.mp hy
      cases y
      · have hlt : value shift ys < Nat.fib (shift + ys.length + 2) := ih false htail
        simp only [List.length_cons]
        rw [← Nat.add_assoc shift ys.length 1, Nat.add_assoc (shift + ys.length) 1]
        cases previous
        · simpa [value] using
            (lt_of_lt_of_le hlt (Nat.fib_le_fib_succ (n := shift + ys.length + 2)))
        · simpa [value] using hlt
      · have hlt : value shift ys < Nat.fib (shift + ys.length + 1) := ih true htail
        have hrec : Nat.fib (shift + ys.length + 3) =
            Nat.fib (shift + ys.length + 1) + Nat.fib (shift + ys.length + 2) :=
          Nat.fib_add_two (n := shift + ys.length + 1)
        cases previous
        · change Nat.fib (shift + ys.length + 2) + value shift ys <
            Nat.fib (shift + ys.length + 3)
          omega
        · simp at hpair

/-- A canonical suffix below position `k = shift + ys.length + 2` has value less than `F_k`. -/
private theorem canonical_suffix_lt (shift : ℕ) (ys : List Bool) (hy : Canonical ys) :
    value shift ys < Nat.fib (shift + ys.length + 2) :=
  canonicalFrom_suffix_lt shift ys false ((canonicalFrom_false_iff ys).2 hy)

private def fibZ (k : ℕ) : ℤ := Nat.fib k

private def digit (b : Bool) : ℤ := if b then 1 else 0

private theorem cast_value_cons (shift : ℕ) (x : Bool) (xs : List Bool) :
    (value shift (x :: xs) : ℤ) =
      digit x * fibZ (shift + xs.length + 2) + (value shift xs : ℤ) := by
  cases x <;> simp [value, digit, fibZ, Nat.cast_add]

private theorem fibZ_add_three (n : ℕ) :
    fibZ (n + 3) = fibZ (n + 1) + fibZ (n + 2) := by
  unfold fibZ
  exact_mod_cast (Nat.fib_add_two (n := n + 1))

private theorem fibZ_pos {n : ℕ} (hn : 0 < n) : 0 < fibZ n := by
  unfold fibZ
  exact_mod_cast (Nat.fib_pos.mpr hn)

private def coefficients : State → ℤ × ℤ
  | .A | .D => (0, 0)
  | .B => (-1, 0)
  | .C => (0, -1)

private def pairValue (n : ℕ) (pq : ℤ × ℤ) : ℤ :=
  pq.1 * fibZ (n + 2) + pq.2 * fibZ (n + 1)

private def advance (pq : ℤ × ℤ) (δ : ℤ) : ℤ × ℤ :=
  (pq.1 + pq.2 + δ, pq.1)

/-- With position `k = n + 1` next, the exact prefix difference is `p F_(k+1) + q F_k`. -/
private def residual (n : ℕ) (state : State) : ℤ :=
  pairValue n (coefficients state)

private theorem pairValue_advance (n : ℕ) (pq : ℤ × ℤ) (δ : ℤ) :
    pairValue n (advance pq δ) = pairValue (n + 1) pq + δ * fibZ (n + 2) := by
  change (pq.1 + pq.2 + δ) * fibZ (n + 2) + pq.1 * fibZ (n + 1) =
    pq.1 * fibZ (n + 3) + pq.2 * fibZ (n + 2) + δ * fibZ (n + 2)
  rw [fibZ_add_three n]
  ring

private theorem coefficients_of_step {state next : State} {x y : Bool}
    (hstep : step state x y = some next) :
    coefficients next = advance (coefficients state) (digit x - digit y) := by
  cases state <;> cases x <;> cases y <;> simp [step] at hstep
  all_goals
    subst next
    decide

-- At D the preceding target bit was one. At B the table itself forces a zero.
private def requiresZero : State → Bool
  | .D => true
  | _ => false

private theorem canonical_after_step {state next : State} {x y : Bool} {ys : List Bool}
    (hstep : step state x y = some next)
    (hy : CanonicalFrom (requiresZero state) (y :: ys)) :
    CanonicalFrom (requiresZero next) ys := by
  have htail := (canonicalFrom_cons.mp hy).2
  have hcanonical : Canonical ys := List.IsChain.tail htail
  cases state <;> cases x <;> cases y <;> simp [step] at hstep
  all_goals
    subst next
    first
    | exact htail
    | exact (canonicalFrom_false_iff ys).2 hcanonical

-- A legal rejected transition leaves a surplus of at least F_k or a deficit
-- of at least F_(k+1), where k = n + 2 is the position just read.
private theorem rejected_cannot_balance {n : ℕ} {state : State} {x y : Bool} {u v : ℤ}
    (hstep : step state x y = none) (hlegal : requiresZero state = false ∨ y = false)
    (hu₀ : 0 ≤ u) (hu : u < fibZ (n + 3))
    (hv₀ : 0 ≤ v) (hv : v < fibZ (n + 2)) :
    pairValue n (advance (coefficients state) (digit x - digit y)) + u - v ≠ 0 := by
  have hrec := fibZ_add_three n
  have hmono : fibZ (n + 1) ≤ fibZ (n + 2) := by
    unfold fibZ
    exact_mod_cast (Nat.fib_le_fib_succ (n := n + 1))
  rw [pairValue_advance]
  cases state <;> cases x <;> cases y <;> simp [step, requiresZero] at hstep hlegal
  all_goals
    norm_num [pairValue, coefficients, digit, Nat.add_assoc]
    omega

private theorem final_iff_residual_zero (n : ℕ) (state : State) :
    AcceptsFrom state [] [] ↔ residual n state = 0 := by
  have h₁ : 0 < fibZ (n + 1) := fibZ_pos (by omega)
  have h₂ : 0 < fibZ (n + 2) := fibZ_pos (by omega)
  cases state <;> norm_num [AcceptsFrom, residual, pairValue, coefficients] <;> omega

-- The unprocessed suffix must exactly cancel the prefix difference.
private theorem acceptsFrom_iff_balance (shift : ℕ) (state : State) (xs ys : List Bool)
    (hlen : xs.length = ys.length) (hy : CanonicalFrom (requiresZero state) ys) :
    AcceptsFrom state xs ys ↔
      residual (shift + xs.length) state + (value shift xs : ℤ) - (value shift ys : ℤ) = 0 := by
  induction xs generalizing state ys with
  | nil =>
      cases ys with
      | nil => simpa [value] using final_iff_residual_zero shift state
      | cons y ys => simp at hlen
  | cons x xs ih =>
      cases ys with
      | nil => simp at hlen
      | cons y ys =>
          have hlen' : xs.length = ys.length := by simpa using hlen
          have hbalance :
              residual (shift + (x :: xs).length) state +
                  (value shift (x :: xs) : ℤ) - (value shift (y :: ys) : ℤ) =
                pairValue (shift + xs.length) (advance (coefficients state) (digit x - digit y)) +
                  (value shift xs : ℤ) - (value shift ys : ℤ) := by
            rw [cast_value_cons shift x xs, cast_value_cons shift y ys, ← hlen', pairValue_advance]
            have hindex : shift + (x :: xs).length = shift + xs.length + 1 := rfl
            rw [hindex]
            simp only [residual]
            ring
          rw [hbalance]
          cases hstep : step state x y with
          | none =>
              obtain ⟨hhead, htail⟩ := canonicalFrom_cons.mp hy
              have hxlt : (value shift xs : ℤ) < fibZ (shift + xs.length + 3) := by
                unfold fibZ
                exact_mod_cast (input_suffix_lt shift xs)
              have hylt : (value shift ys : ℤ) < fibZ (shift + xs.length + 2) := by
                rw [hlen']
                unfold fibZ
                exact_mod_cast (canonical_suffix_lt shift ys (List.IsChain.tail htail))
              simp only [AcceptsFrom, hstep]
              exact ⟨False.elim, rejected_cannot_balance hstep hhead
                (by omega) hxlt (by omega) hylt⟩
          | some next =>
              rw [← coefficients_of_step hstep]
              simp only [AcceptsFrom, hstep]
              exact ih (state := next) (ys := ys) hlen' (canonical_after_step hstep hy)

/-- Berstel acceptance from the initial state is equality of the two finite Fibonacci sums. -/
theorem accepts_iff_value_eq (shift : ℕ) {xs ys : List Bool}
    (hlen : xs.length = ys.length) (hy : Canonical ys) :
    AcceptsFrom .A xs ys ↔ value shift xs = value shift ys := by
  simpa [residual, pairValue, coefficients, sub_eq_zero] using
    acceptsFrom_iff_balance shift .A xs ys hlen ((canonicalFrom_false_iff ys).2 hy)

end WeinsteinBerstel

/-!
# Weighted Berstel transducer

The transitions are those of Berstel's transducer in Shallit (arXiv:2007.14930),
Figure 1. The weights lie in ℤ[t]/(t² + t + 1).
-/

namespace WeinsteinWeightedTransducer

/-- The pair of coefficients of `1` and `t` in the reduced representative. -/
private abbrev Weight := Int × Int

namespace Weight

private def zero : Weight := (0, 0)
private def one : Weight := (1, 0)

private def add (x y : Weight) : Weight :=
  (x.1 + y.1, x.2 + y.2)

/-- Multiplication by `t`, using `t² = -1 - t`. -/
private def mulT (x : Weight) : Weight :=
  (-x.2, x.1 - x.2)

private theorem zero_add (x : Weight) : add zero x = x := by
  cases x
  simp [add, zero]

private theorem add_assoc (x y z : Weight) :
    add (add x y) z = add x (add y z) := by
  apply Prod.ext <;> simp [add, Int.add_assoc]

private theorem mulT_add (x y : Weight) :
    mulT (add x y) = add (mulT x) (mulT y) := by
  apply Prod.ext <;> simp only [add, mulT] <;> omega

end Weight

/-- One entry for each of Berstel's states, in order A, B, C, D. -/
private structure Row (α : Type) where
  a : α
  b : α
  c : α
  d : α
  deriving BEq, ReflBEq, LawfulBEq

private abbrev Vector := Row Weight

private def advance {α : Type} (empty : α) (merge : α → α → α)
    (pushZero pushOne : α → α) (row : Row α) : Bool → Row α
  | false =>
      ⟨merge (merge (pushZero row.a) (pushOne row.c)) (pushZero row.d),
        pushZero row.c, pushOne row.b, empty⟩
  | true =>
      ⟨empty, merge (pushZero row.a) (pushOne row.c), empty, pushOne row.a⟩

/-- Follow both possible input bits for the given target bit. -/
private def weightStep : Vector → Bool → Vector :=
  advance Weight.zero Weight.add id Weight.mulT

private def seed {α : Type} (empty singleton : α) (startInB : Bool) : Row α :=
  if startInB then ⟨empty, singleton, empty, empty⟩
  else ⟨singleton, empty, empty, empty⟩

/-- Start at A, or at B after a forced leading input zero and target one. -/
private def initial (startInB : Bool) : Vector :=
  seed Weight.zero Weight.one startInB

/-- Read the target from the most significant bit to the least significant bit. -/
private def run (start : Vector) (target : List Bool) : Vector :=
  target.foldl weightStep start

private def acceptingWeight (row : Vector) : Weight :=
  Weight.add row.a row.d

/-- The reduced representatives of `0, ±1, ±t, ±t²`. -/
private def allowedWeights : List Weight :=
  [(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1), (-1, -1), (1, 1)]

/-- The reachable rows from both seeds, in breadth-first order. -/
private def table : List Vector :=
  [⟨(1, 0), (0, 0), (0, 0), (0, 0)⟩,
   ⟨(0, 0), (1, 0), (0, 0), (0, 0)⟩,
   ⟨(0, 0), (1, 0), (0, 0), (0, 1)⟩,
   ⟨(0, 0), (0, 0), (0, 1), (0, 0)⟩,
   ⟨(0, 0), (0, 0), (0, 0), (0, 0)⟩,
   ⟨(0, 1), (0, 0), (0, 1), (0, 0)⟩,
   ⟨(-1, -1), (0, 1), (0, 0), (0, 0)⟩,
   ⟨(0, 0), (-1, -1), (0, 0), (0, 0)⟩,
   ⟨(-1, 0), (0, 1), (0, 0), (0, 0)⟩,
   ⟨(0, 0), (-1, 0), (0, 0), (-1, -1)⟩,
   ⟨(-1, -1), (0, 0), (-1, -1), (0, 0)⟩,
   ⟨(0, 0), (-1, -1), (0, 0), (1, 0)⟩,
   ⟨(0, 0), (0, 0), (1, 0), (0, 0)⟩,
   ⟨(-1, 0), (0, 0), (-1, -1), (0, 0)⟩,
   ⟨(0, 0), (-1, 0), (0, 0), (0, -1)⟩,
   ⟨(-1, -1), (0, 0), (0, -1), (0, 0)⟩,
   ⟨(0, -1), (-1, -1), (0, 0), (0, 0)⟩,
   ⟨(0, 0), (0, -1), (0, 0), (1, 0)⟩,
   ⟨(1, 0), (0, 0), (1, 0), (0, 0)⟩,
   ⟨(0, 1), (1, 0), (0, 0), (0, 0)⟩,
   ⟨(0, 0), (0, 1), (0, 0), (0, 0)⟩,
   ⟨(0, 0), (0, 0), (0, 0), (0, -1)⟩,
   ⟨(0, -1), (0, 0), (0, -1), (0, 0)⟩,
   ⟨(0, 0), (0, -1), (0, 0), (0, 0)⟩,
   ⟨(0, 0), (0, 0), (0, 0), (1, 0)⟩,
   ⟨(0, -1), (0, 0), (1, 0), (0, 0)⟩,
   ⟨(0, 0), (0, -1), (0, 0), (1, 1)⟩,
   ⟨(1, 0), (0, 0), (1, 1), (0, 0)⟩,
   ⟨(1, 1), (1, 0), (0, 0), (0, 0)⟩,
   ⟨(0, 0), (1, 1), (0, 0), (0, 1)⟩,
   ⟨(0, 0), (0, 1), (0, 0), (-1, -1)⟩,
   ⟨(0, 0), (0, 0), (-1, -1), (0, 0)⟩,
   ⟨(0, -1), (0, 0), (0, 0), (0, 0)⟩,
   ⟨(1, 0), (0, -1), (0, 0), (0, 0)⟩,
   ⟨(0, 0), (1, 0), (0, 0), (1, 1)⟩,
   ⟨(0, 0), (0, 0), (1, 1), (0, 0)⟩,
   ⟨(0, 0), (0, 0), (0, 0), (1, 1)⟩,
   ⟨(1, 1), (0, 0), (1, 1), (0, 0)⟩,
   ⟨(0, 0), (1, 1), (0, 0), (0, 0)⟩,
   ⟨(0, 0), (0, 0), (0, 0), (0, 1)⟩,
   ⟨(1, 1), (0, 0), (0, 1), (0, 0)⟩,
   ⟨(0, 0), (1, 1), (0, 0), (-1, 0)⟩,
   ⟨(0, 1), (0, 0), (-1, 0), (0, 0)⟩,
   ⟨(1, 0), (-1, -1), (0, 0), (0, 0)⟩,
   ⟨(-1, 0), (1, 1), (0, 0), (0, 0)⟩,
   ⟨(0, 0), (-1, 0), (0, 0), (0, 0)⟩,
   ⟨(1, 1), (0, 0), (0, 0), (0, 0)⟩,
   ⟨(0, 1), (1, 1), (0, 0), (0, 0)⟩,
   ⟨(0, 0), (0, 1), (0, 0), (-1, 0)⟩,
   ⟨(0, 0), (0, 0), (-1, 0), (0, 0)⟩,
   ⟨(0, 1), (0, 0), (0, 0), (0, 0)⟩,
   ⟨(0, 0), (0, 0), (0, 0), (-1, 0)⟩,
   ⟨(-1, 0), (0, 0), (-1, 0), (0, 0)⟩,
   ⟨(0, 0), (0, 0), (0, 0), (-1, -1)⟩,
   ⟨(0, 0), (0, 0), (0, -1), (0, 0)⟩,
   ⟨(0, -1), (-1, 0), (0, 0), (0, 0)⟩,
   ⟨(-1, 0), (0, 0), (0, 0), (0, 0)⟩,
   ⟨(-1, -1), (-1, 0), (0, 0), (0, 0)⟩,
   ⟨(0, 0), (-1, -1), (0, 0), (0, -1)⟩,
   ⟨(-1, -1), (0, 0), (0, 0), (0, 0)⟩,
   ⟨(1, 1), (0, -1), (0, 0), (0, 0)⟩]

set_option maxRecDepth 4096 in
set_option maxHeartbeats 1000000 in
private theorem table_spec {row : Vector} (h : row ∈ table) :
    weightStep row false ∈ table ∧ weightStep row true ∈ table ∧
      acceptingWeight row ∈ allowedWeights := by
  have checked :
      table.all (fun row => decide (weightStep row false ∈ table ∧ weightStep row true ∈ table ∧
        acceptingWeight row ∈ allowedWeights)) = true := by
    decide +kernel
  exact of_decide_eq_true (List.all_eq_true.mp checked row h)

private theorem initial_mem_table (startInB : Bool) : initial startInB ∈ table := by
  cases startInB <;> decide

private theorem run_mem_table (target : List Bool) (start : Vector)
    (h : start ∈ table) : run start target ∈ table := by
  induction target generalizing start with
  | nil => exact h
  | cons bit rest ih =>
      change run (weightStep start bit) rest ∈ table
      apply ih
      cases bit
      · exact (table_spec h).1
      · exact (table_spec h).2.1

/-- The accepting weight for any target word from either seed is one of the seven
allowed weights. -/
private theorem acceptingWeight_mem (target : List Bool) (startInB : Bool) :
    acceptingWeight (run (initial startInB) target) ∈ allowedWeights :=
  (table_spec (run_mem_table target _ (initial_mem_table startInB))).2.2

/-- The reduced weight `t` raised to the number of ones in an input word. -/
private def inputWeight : List Bool → Weight
  | [] => Weight.one
  | bit :: rest => if bit then Weight.mulT (inputWeight rest) else inputWeight rest

private def sumWeights : List (List Bool) → Weight
  | [] => Weight.zero
  | input :: rest => Weight.add (inputWeight input) (sumWeights rest)

private def inputStep : Row (List (List Bool)) → Bool → Row (List (List Bool)) :=
  advance [] List.append
    (List.map (fun input => input ++ [false]))
    (List.map (fun input => input ++ [true]))

private def initialInputs (startInB : Bool) : Row (List (List Bool)) :=
  seed [] [[]] startInB

/-- Enumerate all input words ending at A or D under the specified transitions.
Both the input and target words are in most-significant-bit-first order. -/
def acceptedInputs (target : List Bool) (startInB : Bool) : List (List Bool) :=
  let row := target.foldl inputStep (initialInputs startInB)
  row.a ++ row.d

private theorem inputWeight_append_bit (input : List Bool) (bit : Bool) :
    inputWeight (input ++ [bit]) =
      if bit then Weight.mulT (inputWeight input) else inputWeight input := by
  induction input with
  | nil => cases bit <;> rfl
  | cons first rest ih =>
      cases first <;> cases bit <;> simp [inputWeight, ih]

private theorem sumWeights_append (xs ys : List (List Bool)) :
    sumWeights (xs ++ ys) = Weight.add (sumWeights xs) (sumWeights ys) := by
  induction xs with
  | nil => simp [sumWeights, Weight.zero_add]
  | cons input rest ih => simp [sumWeights, ih, Weight.add_assoc]

private theorem sumWeights_push (inputs : List (List Bool)) (bit : Bool) :
    sumWeights (inputs.map (fun input => input ++ [bit])) =
      if bit then Weight.mulT (sumWeights inputs) else sumWeights inputs := by
  induction inputs with
  | nil => cases bit <;> rfl
  | cons input rest ih =>
      cases bit
      · simp [sumWeights, inputWeight_append_bit, ih]
      · simp [sumWeights, inputWeight_append_bit, ih, Weight.mulT_add]

private def weightVector (row : Row (List (List Bool))) : Vector :=
  ⟨sumWeights row.a, sumWeights row.b, sumWeights row.c, sumWeights row.d⟩

private theorem weightVector_step (row : Row (List (List Bool))) (bit : Bool) :
    weightVector (inputStep row bit) = weightStep (weightVector row) bit := by
  cases bit <;> simp [weightVector, inputStep, weightStep, advance, sumWeights,
    sumWeights_append, sumWeights_push, Weight.add_assoc]

private theorem weightVector_initial (startInB : Bool) :
    weightVector (initialInputs startInB) = initial startInB := by
  cases startInB <;> rfl

private theorem weightVector_run (target : List Bool) (row : Row (List (List Bool))) :
    weightVector (target.foldl inputStep row) = run (weightVector row) target := by
  induction target generalizing row with
  | nil => rfl
  | cons bit rest ih =>
      simp only [run, List.foldl_cons, ih, weightVector_step]

/-- The vector recurrence computes the exact sum of the weights of the words
accepted by the defined transitions, for every target word and either seed. -/
private theorem acceptingWeight_eq_sumWeights (target : List Bool) (startInB : Bool) :
    acceptingWeight (run (initial startInB) target) =
      sumWeights (acceptedInputs target startInB) := by
  unfold acceptedInputs
  rw [sumWeights_append]
  have h := weightVector_run target (initialInputs startInB)
  rw [weightVector_initial] at h
  rewrite [← h]
  rfl

open WeinsteinBerstel (State)

private def startState (startInB : Bool) : State :=
  if startInB then .B else .A

private def inputsAt (row : Row (List (List Bool))) : State → List (List Bool)
  | .A => row.a
  | .B => row.b
  | .C => row.c
  | .D => row.d

/-- The deterministic state after reading the two prefixes, if every step succeeds. -/
private def stateAfter : State → List Bool → List Bool → Option State
  | state, [], [] => some state
  | state, x :: xs, y :: ys =>
      (WeinsteinBerstel.step state x y).bind (fun next => stateAfter next xs ys)
  | _, _, _ => none

private theorem stateAfter_snoc (start : State) (input target : List Bool) (x y : Bool) :
    stateAfter start (input ++ [x]) (target ++ [y]) =
      (stateAfter start input target).bind (fun state => WeinsteinBerstel.step state x y) := by
  induction target generalizing start input with
  | nil =>
      cases input with
      | nil => simp [stateAfter]
      | cons head rest =>
          cases rest <;> cases h : WeinsteinBerstel.step start head y <;> simp [stateAfter, h]
  | cons bit target ih =>
      cases input with
      | nil =>
          cases target <;> cases h : WeinsteinBerstel.step start x bit <;> simp [stateAfter, h]
      | cons head input =>
          cases h : WeinsteinBerstel.step start head bit with
          | none => simp [stateAfter, h]
          | some next => simpa [stateAfter, h] using ih next input

private theorem acceptsFrom_iff_stateAfter (start : State) (input target : List Bool) :
    WeinsteinBerstel.AcceptsFrom start input target ↔
      stateAfter start input target = some .A ∨ stateAfter start input target = some .D := by
  induction target generalizing start input with
  | nil => cases input <;> simp [WeinsteinBerstel.AcceptsFrom, stateAfter]
  | cons bit target ih =>
      cases input with
      | nil => simp [WeinsteinBerstel.AcceptsFrom, stateAfter]
      | cons x input =>
          cases h : WeinsteinBerstel.step start x bit with
          | none => simp [WeinsteinBerstel.AcceptsFrom, stateAfter, h]
          | some next =>
              simpa [WeinsteinBerstel.AcceptsFrom, stateAfter, h] using ih next input

private theorem append_bit_eq {input other : List Bool} {x y : Bool} :
    input ++ [x] = other ++ [y] ↔ input = other ∧ x = y := by
  simpa only [List.concat_eq_append] using
    (List.concat_inj (l := input) (l' := other) (a := x) (b := y))

private theorem mem_map_snoc (inputs : List (List Bool)) (input : List Bool) (x y : Bool) :
    input ++ [x] ∈ inputs.map (fun word => word ++ [y]) ↔ input ∈ inputs ∧ x = y := by
  constructor
  · intro h
    obtain ⟨word, hword, heq⟩ := List.mem_map.mp h
    obtain ⟨rfl, rfl⟩ := append_bit_eq.mp heq
    exact ⟨hword, rfl⟩
  · rintro ⟨hinput, rfl⟩
    exact List.mem_map.mpr ⟨input, hinput, rfl⟩

private theorem exists_state (p : State → Prop) :
    (∃ state, p state) ↔ p .A ∨ p .B ∨ p .C ∨ p .D := by
  constructor
  · rintro ⟨state, h⟩
    cases state
    · exact Or.inl h
    · exact Or.inr (Or.inl h)
    · exact Or.inr (Or.inr (Or.inl h))
    · exact Or.inr (Or.inr (Or.inr h))
  · rintro (h | h | h | h)
    · exact ⟨.A, h⟩
    · exact ⟨.B, h⟩
    · exact ⟨.C, h⟩
    · exact ⟨.D, h⟩

private theorem mem_inputStep_snoc (row : Row (List (List Bool))) (input : List Bool)
    (x y : Bool) (next : State) :
    input ++ [x] ∈ inputsAt (inputStep row y) next ↔
      ∃ state, input ∈ inputsAt row state ∧ WeinsteinBerstel.step state x y = some next := by
  rw [exists_state]
  cases y <;> cases next <;> cases x <;>
    simp [inputsAt, inputStep, advance, mem_map_snoc, WeinsteinBerstel.step]

private theorem inputsAt_ne_of_mem {row : Row (List (List Bool))} {start : State}
    {target : List Bool}
    (hmem : ∀ input state, input ∈ inputsAt row state ↔
      stateAfter start input target = some state)
    {source other : State} (hne : source ≠ other) {u v : List Bool}
    (hu : u ∈ inputsAt row source) (hv : v ∈ inputsAt row other) : u ≠ v := by
  intro heq
  subst v
  exact hne (Option.some.inj (((hmem u source).mp hu).symm.trans ((hmem u other).mp hv)))

private theorem inputStep_nodup (row : Row (List (List Bool))) {start : State}
    {target : List Bool}
    (hmem : ∀ input state, input ∈ inputsAt row state ↔
      stateAfter start input target = some state)
    (hnodup : ∀ state, (inputsAt row state).Nodup) (bit : Bool) (next : State) :
    (inputsAt (inputStep row bit) next).Nodup := by
  have map_nodup (source : State) (x : Bool) :
      ((inputsAt row source).map (fun input => input ++ [x])).Nodup :=
    List.Pairwise.map
      (f := fun input : List Bool => input ++ [x])
      (fun _ _ h heq => h (List.append_cancel_right heq)) (hnodup source)
  have maps_ne (source other : State) (x y : Bool) (hne : source ≠ other) :
      ∀ u ∈ (inputsAt row source).map (fun word => word ++ [x]),
        ∀ v ∈ (inputsAt row other).map (fun word => word ++ [y]), u ≠ v := by
    intro u hu v hv heq
    obtain ⟨input, hinput, hu'⟩ := List.mem_map.mp hu
    obtain ⟨rest, hrest, hv'⟩ := List.mem_map.mp hv
    exact inputsAt_ne_of_mem hmem hne hinput hrest
      (append_bit_eq.mp (hu'.trans (heq.trans hv'.symm))).1
  have ac_nodup :
      ((row.a.map (fun input => input ++ [false])) ++
        (row.c.map (fun input => input ++ [true]))).Nodup :=
    List.nodup_append.mpr
      ⟨map_nodup .A false, map_nodup .C true, maps_ne .A .C false true (by decide)⟩
  cases bit <;> cases next <;> simp only [inputsAt, inputStep, advance]
  · refine List.nodup_append.mpr ⟨ac_nodup, map_nodup .D false, ?_⟩
    intro u hu
    rcases List.mem_append.mp hu with hu | hu
    · exact maps_ne .A .D false false (by decide) u hu
    · exact maps_ne .C .D true false (by decide) u hu
  · exact map_nodup .C false
  · exact map_nodup .B true
  · exact List.nodup_nil
  · exact List.nodup_nil
  · exact ac_nodup
  · exact List.nodup_nil
  · exact map_nodup .A true

/-- Each row entry lists exactly the prefixes reaching its state, once each. -/
private theorem inputRows_spec (target : List Bool) (startInB : Bool) :
    (∀ input state, input ∈ inputsAt (target.foldl inputStep (initialInputs startInB)) state ↔
      stateAfter (startState startInB) input target = some state) ∧
    (∀ state, (inputsAt (target.foldl inputStep (initialInputs startInB)) state).Nodup) := by
  induction target using List.reverseRecOn with
  | nil =>
      constructor
      · intro input state
        cases startInB <;> cases state <;> cases input <;>
          simp [initialInputs, seed, inputsAt, startState, stateAfter]
      · intro state
        cases startInB <;> cases state <;> simp [initialInputs, seed, inputsAt]
  | append_singleton target bit ih =>
      simp only [List.foldl_append, List.foldl_cons, List.foldl_nil]
      constructor
      · intro input state
        induction input using List.reverseRecOn with
        | nil =>
            have hnone : stateAfter (startState startInB) [] (target ++ [bit]) = none := by
              cases target <;> rfl
            cases bit <;> cases state <;> simp [inputsAt, inputStep, advance, hnone, List.mem_map]
        | append_singleton input x _ =>
            simp only [mem_inputStep_snoc, stateAfter_snoc, Option.bind_eq_some_iff, ih.1]
      · exact inputStep_nodup _ ih.1 ih.2 bit

/-- An enumerated input is exactly a word accepted by Berstel's relation from the chosen seed. -/
theorem mem_acceptedInputs_iff (target : List Bool) (startInB : Bool) (input : List Bool) :
    input ∈ acceptedInputs target startInB ↔
      WeinsteinBerstel.AcceptsFrom (if startInB then .B else .A) input target := by
  rw [acceptsFrom_iff_stateAfter]
  simp only [acceptedInputs, List.mem_append]
  have hmem := (inputRows_spec target startInB).1
  simpa only [inputsAt, startState] using or_congr (hmem input .A) (hmem input .D)

/-- Every accepted input occurs once in the enumeration from either seed. -/
theorem acceptedInputs_nodup (target : List Bool) (startInB : Bool) :
    (acceptedInputs target startInB).Nodup := by
  unfold acceptedInputs
  obtain ⟨hmem, hnodup⟩ := inputRows_spec target startInB
  exact List.nodup_append.mpr
    ⟨hnodup .A, hnodup .D, fun _ hu _ hv =>
      inputsAt_ne_of_mem hmem (source := .A) (other := .D) (by decide) hu hv⟩

end WeinsteinWeightedTransducer

namespace WeinsteinResidueReadout

open WeinsteinWeightedTransducer

/-- Count the words whose number of true bits has the given remainder modulo three. -/
def residueCount (inputs : List (List Bool)) (residue : Nat) : Nat :=
  inputs.countP (fun input => input.count true % 3 == residue)

private theorem count_mod_three_cases (input : List Bool) :
    input.count true % 3 = 0 ∨ input.count true % 3 = 1 ∨ input.count true % 3 = 2 := by
  have hlt : input.count true % 3 < 3 := Nat.mod_lt _ (by decide)
  omega

/-- The remainders zero, one, and two give the reduced weights of `1`, `t`, and `t²`. -/
private theorem inputWeight_eq_count_mod (input : List Bool) :
    inputWeight input =
      if input.count true % 3 = 0 then (1, 0)
      else if input.count true % 3 = 1 then (0, 1)
      else (-1, -1) := by
  induction input with
  | nil => rfl
  | cons bit rest ih =>
      cases bit with
      | false =>
          simpa [inputWeight, List.count_cons] using ih
      | true =>
          rw [List.count_cons_self]
          change Weight.mulT (inputWeight rest) = _
          rw [ih, Nat.add_mod (rest.count true) 1 3]
          rcases count_mod_three_cases rest with h | h | h <;> rw [h] <;> rfl

/-- The two coefficients are the exact differences from the residue-two count. -/
private theorem sumWeights_eq_residueCounts (inputs : List (List Bool)) :
    sumWeights inputs =
      ((residueCount inputs 0 : Int) - (residueCount inputs 2 : Int),
       (residueCount inputs 1 : Int) - (residueCount inputs 2 : Int)) := by
  induction inputs with
  | nil => rfl
  | cons input rest ih =>
      rw [sumWeights, ih, inputWeight_eq_count_mod]
      simp only [residueCount, List.countP_cons]
      rcases count_mod_three_cases input with h | h | h <;>
        rw [h] <;> apply Prod.ext <;> simp [Weight.add] <;> omega

private theorem residueCounts_balanced_of_mem {n₀ n₁ n₂ : Nat}
    (h : ((n₀ : Int) - (n₂ : Int), (n₁ : Int) - (n₂ : Int)) ∈ allowedWeights) :
    Int.natAbs ((n₀ : Int) - (n₁ : Int)) ≤ 1 ∧
      Int.natAbs ((n₀ : Int) - (n₂ : Int)) ≤ 1 ∧
      Int.natAbs ((n₁ : Int) - (n₂ : Int)) ≤ 1 ∧
      (n₀ = n₁ ∨ n₀ = n₂ ∨ n₁ = n₂) := by
  simp only [allowedWeights, List.mem_cons, List.not_mem_nil, or_false, Prod.mk.injEq] at h
  rcases h with h | h | h | h | h | h | h <;>
    rcases h with ⟨h₀, h₁⟩ <;>
    refine ⟨?_, ?_, ?_, ?_⟩ <;> omega

/-- For any target and either seed, each pair of residue counts differs by at most
one, and at least two of the counts are equal. -/
theorem acceptedInputs_residueCounts_balanced (target : List Bool) (startInB : Bool) :
    let inputs := acceptedInputs target startInB
    let n₀ := residueCount inputs 0
    let n₁ := residueCount inputs 1
    let n₂ := residueCount inputs 2
    Int.natAbs ((n₀ : Int) - (n₁ : Int)) ≤ 1 ∧
      Int.natAbs ((n₀ : Int) - (n₂ : Int)) ≤ 1 ∧
      Int.natAbs ((n₁ : Int) - (n₂ : Int)) ≤ 1 ∧
      (n₀ = n₁ ∨ n₀ = n₂ ∨ n₁ = n₂) := by
  have h := acceptingWeight_mem target startInB
  rw [acceptingWeight_eq_sumWeights, sumWeights_eq_residueCounts] at h
  exact residueCounts_balanced_of_mem h

end WeinsteinResidueReadout
