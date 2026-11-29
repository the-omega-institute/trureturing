/- GID: D5/S3/FiniteGroups/HeapDiscrepancy/SignedDoublingThermometer
   generality: G
   mirror-B: D5/B/S3/FiniteGroups/HeapDiscrepancy/SignedDoublingThermometer
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Signed doubling realizes every torsion exponent through the heap comparison bound. -/

import OmegaMath.Algebra.Group.Basic
import Init.Data.List.Lemmas
import Lean.Elab.Tactic.Omega
import OmegaBuild.Commands

-- The interpreter uses the official Nat and List, with OmegaMath group laws.
compile_only_with_mathlib

set_option autoImplicit false

namespace D5.S3.FiniteGroups.HeapDiscrepancy.SignedDoublingThermometer

universe u

variable {A : Type u} (G : Omega.AddGroup A)

/-- The ternary group heap. -/
def heap (x y z : A) : A := G.add (G.sub x y) z

/-- The natural power of one element in additive notation. -/
def multiple (x : A) : Nat → A
  | 0 => G.zero
  | n + 1 => G.add (multiple x n) x

private theorem add_zero (h : G.Laws) (x : A) : G.add x G.zero = x := by
  have remove (a y : A) : G.add (G.neg a) (G.add a y) = y := by
    rw [← h.1, h.2.2, h.2.1]
  have e : G.add (G.neg x) (G.add x G.zero) = G.add (G.neg x) x :=
    (remove x G.zero).trans (h.2.2 x).symm
  exact (remove (G.neg x) _).symm.trans
    ((congrArg (G.add (G.neg (G.neg x))) e).trans (remove (G.neg x) _))

private theorem add_right_cancel (h : G.Laws) {a b : A} (c : A)
    (e : G.add a c = G.add b c) : a = b := by
  have remove (x : A) : G.add (G.add x c) (G.neg c) = x := by
    rw [h.1, Omega.AddGroup.addNegCancel h, add_zero G h]
  exact (remove a).symm.trans ((congrArg (fun x => G.add x (G.neg c)) e).trans (remove b))

private theorem right_translate_heap (h : G.Laws) (o x y z : A) :
    heap G (G.add x o) (G.add y o) (G.add z o) = G.add (heap G x y z) o := by
  have e : G.sub (G.add x o) (G.add y o) = G.sub x y := by
    apply add_right_cancel G h (G.add y o)
    rw [Omega.AddGroup.subAddCancel h, ← h.1, Omega.AddGroup.subAddCancel h]
  unfold heap
  rw [e, h.1]

private theorem multiple_add (h : G.Laws) (x : A) (a b : Nat) :
    multiple G x (a + b) = G.add (multiple G x a) (multiple G x b) := by
  induction b with
  | zero => exact (add_zero G h _).symm
  | succ b ih =>
    change G.add (multiple G x (a + b)) x = G.add (multiple G x a) (G.add (multiple G x b) x)
    rw [ih, h.1]

/-- The two signed branches use the origin and the base as their middle entries. -/
inductive Step where
  | hold
  | even
  | odd
  deriving DecidableEq, Repr

private def Step.middle (o b : A) : Step → A
  | .odd => b
  | _ => o

private def Step.right (o u : A) : Step → A
  | .hold => o
  | _ => u

private def next (o b u : A) (s : Step) : A :=
  heap G u (s.middle o b) (s.right o u)

/-- Ceil-halving generates an exact-length program. Holds preserve the current label. -/
def program : Nat → Nat → List Step
  | 0, _ => []
  | r + 1, j =>
    if j ≤ 1 then program r j ++ [.hold]
    else program r ((j + 1) / 2) ++ [if j % 2 = 0 then .even else .odd]

private def endpoint (o b : A) : A → List Step → A
  | u, [] => u
  | u, s :: ss => endpoint o b (next G o b u s) ss

private theorem endpoint_append (o b u : A) (ss tt : List Step) :
    endpoint G o b u (ss ++ tt) = endpoint G o b (endpoint G o b u ss) tt := by
  induction ss generalizing u with
  | nil => rfl
  | cons s ss ih => exact ih (next G o b u s)

private theorem even_step (h : G.Laws) (o b : A) (a : Nat) :
    next G o b (G.add (multiple G (G.sub b o) a) o) .even =
      G.add (multiple G (G.sub b o) (a + a)) o := by
  let x := G.sub b o
  have oz : o = G.add G.zero o := (h.2.1 _).symm
  change heap G (G.add (multiple G x a) o) o (G.add (multiple G x a) o) = _
  conv => lhs; arg 3; rw [oz]
  rw [right_translate_heap G h]
  conv => rhs; rw [multiple_add G h]
  have sub_zero (y : A) : G.sub y G.zero = y :=
    (add_zero G h _).symm.trans (Omega.AddGroup.subAddCancel h _ _)
  simp only [heap, sub_zero]
  rfl

private theorem odd_step (h : G.Laws) (o b : A) (a : Nat) :
    next G o b (G.add (multiple G (G.sub b o) (a + 1)) o) .odd =
      G.add (multiple G (G.sub b o) (a + (a + 1))) o := by
  let x := G.sub b o
  have bx : b = G.add x o := (Omega.AddGroup.subAddCancel h b o).symm
  change heap G (G.add (multiple G x (a + 1)) o) b (G.add (multiple G x (a + 1)) o) = _
  conv => lhs; arg 3; rw [bx]
  rw [right_translate_heap G h]
  conv => rhs; rw [multiple_add G h]
  change G.add (G.add (G.sub (G.add (multiple G x a) x) x) (multiple G x (a + 1))) o = _
  unfold Omega.AddGroup.sub
  rw [h.1 (multiple G x a), Omega.AddGroup.addNegCancel h, add_zero G h]
  rfl

private theorem endpoint_eq (h : G.Laws) (o b : A) (r j : Nat)
    (lo : 1 ≤ j) (hi : j ≤ 2 ^ r) :
    endpoint G o b b (program r j) = G.add (multiple G (G.sub b o) j) o := by
  induction r generalizing j with
  | zero =>
    have hj : j = 1 := by simpa using Nat.le_antisymm hi lo
    subst j
    change b = G.add (G.add G.zero (G.sub b o)) o
    rw [h.2.1, Omega.AddGroup.subAddCancel h]
  | succ r ih =>
    rw [program]
    split
    · rename_i small
      have hj : j = 1 := Nat.le_antisymm small lo
      subst j
      rw [endpoint_append, ih 1 (by omega) (Nat.two_pow_pos r)]
      exact Omega.AddGroup.subAddCancel h _ _
    · rename_i large
      let a := (j + 1) / 2
      have ha : 1 ≤ a := by dsimp [a]; omega
      have hbound : a ≤ 2 ^ r := by
        rw [Nat.pow_succ] at hi
        dsimp [a]
        omega
      rw [endpoint_append, ih a ha hbound]
      split
      · rename_i even
        have e : j = a + a := by dsimp [a]; omega
        exact (even_step G h o b a).trans (congrArg (fun m => G.add (multiple G (G.sub b o) m) o) e.symm)
      · rename_i odd
        have e : j = (a - 1) + (a - 1 + 1) := by dsimp [a]; omega
        have ea : a - 1 + 1 = a := by omega
        have step := odd_step G h o b (a - 1)
        rw [ea] at step e
        exact step.trans (congrArg (fun m => G.add (multiple G (G.sub b o) m) o) e.symm)

/-- A row records three heap inputs and their prescribed output. -/
structure Row (A : Type u) where
  left : A
  middle : A
  right : A
  output : A
  deriving DecidableEq, Repr

/-- A row holds when its prescribed output equals the ternary heap operation. -/
def Row.Holds (q : Row A) : Prop := heap G q.left q.middle q.right = q.output

instance [DecidableEq A] (q : Row A) : Decidable (q.Holds G) :=
  inferInstanceAs (Decidable (heap G q.left q.middle q.right = q.output))

private def rows (o b : A) : A → List Step → List (Row A)
  | _, [] => []
  | u, s :: ss =>
    let v := next G o b u s
    ⟨u, s.middle o b, s.right o u, if ss.isEmpty then o else v⟩ :: rows o b v ss

/-- Ordered comparisons with final output forced to be the chosen origin. -/
def measurement (r j : Nat) (o b : A) : List (Row A) :=
  rows G o b b (program r j)

/-- At zero comparisons the initial label is also the terminal label. -/
def passes : Nat → Nat → A → A → Prop
  | 0, _, o, b => b = o
  | r + 1, j, o, b => ∀ q ∈ measurement G (r + 1) j o b, q.Holds G

private theorem rows_length (o b u : A) (ss : List Step) :
    (rows G o b u ss).length = ss.length := by
  induction ss generalizing u with
  | nil => rfl
  | cons s ss ih => simp only [rows, List.length_cons, ih]

private theorem program_length (r j : Nat) : (program r j).length = r := by
  induction r generalizing j with
  | zero => rfl
  | succ r ih =>
    rw [program]
    split <;> simp only [List.length_append, List.length_cons, List.length_nil, ih]

private theorem rows_hold_iff (o b u : A) (ss : List Step) (hn : ss ≠ []) :
    (∀ q ∈ rows G o b u ss, q.Holds G) ↔ endpoint G o b u ss = o := by
  induction ss generalizing u with
  | nil => exact (hn rfl).elim
  | cons s ss ih =>
    cases ss with
    | nil => simp [rows, endpoint, Row.Holds, next]
    | cons t ts =>
      change (∀ q ∈ ⟨u, s.middle o b, s.right o u, next G o b u s⟩ ::
          rows G o b (next G o b u s) (t :: ts), q.Holds G) ↔
        endpoint G o b (next G o b u s) (t :: ts) = o
      simp only [List.mem_cons, forall_eq_or_imp]
      exact ⟨fun h => (ih _ (by simp)).mp h.2, fun h =>
        ⟨rfl, (ih _ (by simp)).mpr h⟩⟩

/-- The constructed list has exactly the allotted number of comparisons. Its positive-budget
success condition detects actual torsion, with the zero-budget endpoint interpreted directly. -/
theorem measurement_spec (h : G.Laws) (r j : Nat) (lo : 1 ≤ j) (hi : j ≤ 2 ^ r) (o b : A) :
    (measurement G r j o b).length = r ∧
      (passes G r j o b ↔ multiple G (G.sub b o) j = G.zero) := by
  refine ⟨(rows_length G o b b _).trans (program_length r j), ?_⟩
  have hend : endpoint G o b b (program r j) = o ↔ multiple G (G.sub b o) j = G.zero := by
    rw [endpoint_eq G h o b r j lo hi]
    constructor
    · intro e
      exact add_right_cancel G h o (e.trans (h.2.1 o).symm)
    · intro e
      exact (congrArg (fun x => G.add x o) e).trans (h.2.1 o)
  cases r with
  | zero => exact hend
  | succ r =>
    apply Iff.trans (rows_hold_iff G o b b _ ?_) hend
    intro e
    have len := program_length (r + 1) j
    rw [e] at len
    contradiction

private theorem first_step (r j : Nat) (hi : j ≤ 2 ^ (r + 1)) :
    ∃ s ss, program (r + 1) j = s :: ss ∧ s ≠ .odd := by
  induction r generalizing j with
  | zero =>
    have hj : j ≤ 2 := hi
    rw [program]
    split
    · exact ⟨.hold, [], rfl, by decide⟩
    · rename_i hl
      have : j = 2 := by omega
      subst j
      exact ⟨.even, [], rfl, by decide⟩
  | succ r ih =>
    rw [program]
    split
    · rename_i hs
      obtain ⟨s, ss, hss, hno⟩ := ih j (Nat.le_trans hs (Nat.two_pow_pos _))
      exact ⟨s, ss ++ [.hold], by rw [hss]; rfl, hno⟩
    · have ha : (j + 1) / 2 ≤ 2 ^ (r + 1) := by
        rw [Nat.pow_succ] at hi
        omega
      obtain ⟨s, ss, hss, hno⟩ := ih _ ha
      refine ⟨s, ss ++ [if j % 2 = 0 then .even else .odd], ?_, hno⟩
      rw [hss]
      rfl

/-- A positive-budget measurement records its origin and base in the first row. -/
theorem measurement_injective (r j : Nat) (hi : j ≤ 2 ^ (r + 1)) :
    Function.Injective (fun p : A × A => measurement G (r + 1) j p.1 p.2) := by
  obtain ⟨s, ss, hp, hs⟩ := first_step r j hi
  intro p p' e
  have headFields (p : A × A) :
      ((measurement G (r + 1) j p.1 p.2).head?).map
        (fun q => (q.middle, q.left)) = some p := by
    unfold measurement
    rw [hp]
    cases s with
    | hold => rfl
    | even => rfl
    | odd => exact (hs rfl).elim
  exact Option.some.inj ((headFields p).symm.trans
    ((congrArg (fun qs : List (Row A) => qs.head?.map (fun q => (q.middle, q.left))) e).trans
      (headFields p')))

end D5.S3.FiniteGroups.HeapDiscrepancy.SignedDoublingThermometer
