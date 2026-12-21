/- GID: D5/S0/Computability/BinaryMachine/PositiveExactOne/PositiveExactOneGadgets
   generality: G
   mirror-B: none(waiver:covered-by-foucaud-rational-threshold-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Positive Exact One Gadgets for the binary uni-domination reduction. -/

import D5.S0.Computability.BinaryMachine.PositiveExactOne.PositiveExactOne
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

namespace Foucaud45946.PositiveExactOne

open Complexity

def positiveRep (v : Nat) : Nat := 4 + 2 * v

def negativeRep (v : Nat) : Nat := 5 + 2 * v

def clauseBase (n : Nat) : Nat := 4 + 2 * n

def readAssignment (a : SAT.Assignment) : SAT.Assignment :=
  fun v => a (positiveRep v)

def complementRep (l : SAT.Literal) : Nat :=
  if l.positive then negativeRep l.var else positiveRep l.var

def Representatives (a : SAT.Assignment) (n : Nat) : Prop :=
  ∀ v < n, a (negativeRep v) = !(a (positiveRep v))

def repClause (v : Nat) : Triple := ⟨positiveRep v, negativeRep v, 1⟩

def repClauses (n : Nat) : Formula := (List.range n).map repClause

theorem rep_indices {v n : Nat} (h : v < n) :
    positiveRep v < clauseBase n ∧ negativeRep v < clauseBase n := by
  simp only [positiveRep, negativeRep, clauseBase]
  omega

theorem complementRep_below {l : SAT.Literal} {n : Nat} (h : l.var < n) :
    complementRep l < clauseBase n := by
  obtain ⟨hp, hn⟩ := rep_indices h
  cases hs : l.positive <;> simp_all [complementRep]

theorem repClause_holds_iff (a : SAT.Assignment) (v : Nat) (hf : a 1 = false) :
    (repClause v).Holds a ↔ a (negativeRep v) = !(a (positiveRep v)) := by
  simp only [repClause, Triple.Holds, hf]
  cases a (positiveRep v) <;> cases a (negativeRep v) <;> simp [bit]

theorem repClauses_iff (a : SAT.Assignment) (n : Nat) (hf : a 1 = false) :
    Satisfies a (repClauses n) ↔ Representatives a n := by
  simp only [Satisfies, repClauses, List.mem_map, List.mem_range, Representatives]
  constructor
  · intro ha v hv
    exact (repClause_holds_iff a v hf).mp (ha _ ⟨v, hv, rfl⟩)
  · rintro ha _ ⟨v, hv, rfl⟩
    exact (repClause_holds_iff a v hf).mpr (ha v hv)

theorem repClauses_length (n : Nat) : (repClauses n).length = n := by
  simp [repClauses]

theorem repClauses_wellFormed (n : Nat) : WellFormed (repClauses n) := by
  rintro _ ht
  obtain ⟨v, _, rfl⟩ := List.mem_map.mp ht
  simp only [repClause, Triple.Distinct, positiveRep, negativeRep]
  omega

theorem repClauses_below (n : Nat) : Below (repClauses n) (clauseBase n) := by
  rintro _ ht
  obtain ⟨v, hv, rfl⟩ := List.mem_map.mp ht
  obtain ⟨hp, hn⟩ := rep_indices (List.mem_range.mp hv)
  exact ⟨hp, hn, by change 1 < clauseBase n; simp [clauseBase]; omega⟩

theorem complementRep_value {a : SAT.Assignment} {n : Nat} {l : SAT.Literal}
    (hr : Representatives a n) (hl : l.var < n) :
    a (complementRep l) = !(SAT.evalLiteral (readAssignment a) l) := by
  have h := hr l.var hl
  cases hs : l.positive <;> simp [complementRep, SAT.evalLiteral, readAssignment, hs, h]

/-- A short disjunction is padded by repeating its last literal. -/
structure LiteralTriple where
  first : SAT.Literal
  second : SAT.Literal
  third : SAT.Literal

def LiteralTriple.Below (t : LiteralTriple) (n : Nat) : Prop :=
  t.first.var < n ∧ t.second.var < n ∧ t.third.var < n

def LiteralTriple.eval (a : SAT.Assignment) (t : LiteralTriple) : Bool :=
  SAT.evalLiteral a t.first || SAT.evalLiteral a t.second || SAT.evalLiteral a t.third

def normalize : SAT.Clause → Option LiteralTriple
  | [x] => some ⟨x, x, x⟩
  | [x, y] => some ⟨x, y, y⟩
  | [x, y, z] => some ⟨x, y, z⟩
  | _ => none

theorem normalize_some {c : SAT.Clause} :
    (∃ t, normalize c = some t) ↔ c ≠ [] ∧ c.length ≤ 3 := by
  rcases c with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, rest⟩⟩⟩⟩ <;> simp [normalize]

theorem normalize_eval {c : SAT.Clause} {t : LiteralTriple} (h : normalize c = some t)
    (a : SAT.Assignment) : t.eval a = SAT.evalClause a c := by
  rcases c with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, rest⟩⟩⟩⟩ <;>
    simp [normalize] at h
  all_goals subst t
  all_goals simp [LiteralTriple.eval, Bool.or_assoc]

theorem normalize_below {c : SAT.Clause} {t : LiteralTriple} {n : Nat}
    (h : normalize c = some t) (hc : ∀ l ∈ c, (l : SAT.Literal).var < n) : t.Below n := by
  rcases c with _ | ⟨x, _ | ⟨y, _ | ⟨z, _ | ⟨w, rest⟩⟩⟩⟩ <;>
    simp [normalize] at h
  all_goals subst t
  all_goals exact ⟨hc _ (by simp), hc _ (by simp), hc _ (by simp)⟩

/-- Three selectors and three independent slack variables occupy six consecutive indices. -/
def clauseBlock (start : Nat) (t : LiteralTriple) : Formula :=
  [⟨start, start + 1, start + 2⟩,
   ⟨start, complementRep t.first, start + 3⟩,
   ⟨start + 1, complementRep t.second, start + 4⟩,
   ⟨start + 2, complementRep t.third, start + 5⟩]

@[simp] theorem clauseBlock_length (start : Nat) (t : LiteralTriple) :
    (clauseBlock start t).length = 4 := rfl

theorem clauseBlock_wellFormed {start n : Nat} {t : LiteralTriple}
    (hn : clauseBase n ≤ start) (ht : t.Below n) : WellFormed (clauseBlock start t) := by
  obtain ⟨hx, hy, hz⟩ := ht
  have h₁ := complementRep_below hx
  have h₂ := complementRep_below hy
  have h₃ := complementRep_below hz
  simp only [WellFormed, clauseBlock, List.mem_cons, List.not_mem_nil, or_false]
  intro q hq
  rcases hq with rfl | rfl | rfl | rfl <;> simp only [Triple.Distinct] <;> omega

theorem clauseBlock_below {start n : Nat} {t : LiteralTriple}
    (hn : clauseBase n ≤ start) (ht : t.Below n) : Below (clauseBlock start t) (start + 6) := by
  obtain ⟨hx, hy, hz⟩ := ht
  have h₁ := complementRep_below hx
  have h₂ := complementRep_below hy
  have h₃ := complementRep_below hz
  simp only [Below, clauseBlock, List.mem_cons, List.not_mem_nil, or_false]
  intro q hq
  rcases hq with rfl | rfl | rfl | rfl <;> dsimp <;> omega

theorem selection_implies_truth {selected value slack : Bool}
    (h : bit selected + bit (!value) + bit slack = 1) (hs : selected = true) :
    value = true := by
  subst selected
  cases value <;> cases slack <;> simp_all [bit]

theorem selection_has_true {s₁ s₂ s₃ : Bool} (h : bit s₁ + bit s₂ + bit s₃ = 1) :
    (s₁ || s₂ || s₃) = true := by
  cases s₁ <;> cases s₂ <;> cases s₃ <;> simp_all [bit]

theorem clauseBlock_read {a : SAT.Assignment} {n start : Nat} {t : LiteralTriple}
    (hr : Representatives a n) (ht : t.Below n) (ha : Satisfies a (clauseBlock start t)) :
    t.eval (readAssignment a) = true := by
  obtain ⟨hx, hy, hz⟩ := ht
  simp only [clauseBlock, satisfies_cons, satisfies_nil, and_true, Triple.Holds] at ha
  obtain ⟨hsel, h₁, h₂, h₃⟩ := ha
  rw [complementRep_value hr hx] at h₁
  rw [complementRep_value hr hy] at h₂
  rw [complementRep_value hr hz] at h₃
  have hs := selection_has_true hsel
  simp only [LiteralTriple.eval, Bool.or_eq_true] at hs ⊢
  rcases hs with (hs | hs) | hs
  · exact Or.inl (Or.inl (selection_implies_truth h₁ hs))
  · exact Or.inl (Or.inr (selection_implies_truth h₂ hs))
  · exact Or.inr (selection_implies_truth h₃ hs)

def secondSelector (x y : Bool) : Bool := !x && y

def thirdSelector (x y z : Bool) : Bool := !x && !y && z

def slackValue (value selected : Bool) : Bool := value && !selected

def blockValues (x y z : Bool) : List Bool :=
  [x, secondSelector x y, thirdSelector x y z,
   slackValue x x, slackValue y (secondSelector x y), slackValue z (thirdSelector x y z)]

def writeBlock (a : SAT.Assignment) (start : Nat) (x y z : Bool) : SAT.Assignment :=
  fun v => if start ≤ v ∧ v < start + 6 then (blockValues x y z)[v - start]?.getD false
    else a v

theorem writeBlock_preserves {a : SAT.Assignment} {start v : Nat} {x y z : Bool}
    (hv : v < start) : writeBlock a start x y z v = a v := by
  simp [writeBlock, show ¬ start ≤ v by omega]

theorem writeBlock_at (a : SAT.Assignment) (start : Nat) (x y z : Bool) (k : Nat) (hk : k < 6) :
    writeBlock a start x y z (start + k) = (blockValues x y z)[k]?.getD false := by
  simp [writeBlock, show start + k < start + 6 by omega]

theorem blockValues_correct {x y z : Bool} (h : (x || y || z) = true) :
    bit x + bit (secondSelector x y) + bit (thirdSelector x y z) = 1 ∧
    bit x + bit (!x) + bit (slackValue x x) = 1 ∧
    bit (secondSelector x y) + bit (!y) + bit (slackValue y (secondSelector x y)) = 1 ∧
    bit (thirdSelector x y z) + bit (!z) + bit (slackValue z (thirdSelector x y z)) = 1 := by
  cases x <;> cases y <;> cases z <;> simp_all [bit, secondSelector, thirdSelector, slackValue]

theorem clauseBlock_write {a : SAT.Assignment} {n start : Nat} {t : LiteralTriple}
    (hn : clauseBase n ≤ start) (hr : Representatives a n) (ht : t.Below n)
    (he : t.eval (readAssignment a) = true) :
    Satisfies (writeBlock a start (SAT.evalLiteral (readAssignment a) t.first)
      (SAT.evalLiteral (readAssignment a) t.second) (SAT.evalLiteral (readAssignment a) t.third))
      (clauseBlock start t) := by
  let x := SAT.evalLiteral (readAssignment a) t.first
  let y := SAT.evalLiteral (readAssignment a) t.second
  let z := SAT.evalLiteral (readAssignment a) t.third
  change (x || y || z) = true at he
  let b := writeBlock a start x y z
  change Satisfies b (clauseBlock start t)
  obtain ⟨hx, hy, hz⟩ := ht
  have hcomp (l : SAT.Literal) (hl : l.var < n) :
      b (complementRep l) = !(SAT.evalLiteral (readAssignment a) l) :=
    (writeBlock_preserves (Nat.lt_of_lt_of_le (complementRep_below hl) hn)).trans
      (complementRep_value hr hl)
  have h₀ : b start = x := writeBlock_at a start x y z 0 (by decide)
  have h₁ : b (start + 1) = secondSelector x y := writeBlock_at a start x y z 1 (by decide)
  have h₂ : b (start + 2) = thirdSelector x y z := writeBlock_at a start x y z 2 (by decide)
  have h₃ : b (start + 3) = slackValue x x := writeBlock_at a start x y z 3 (by decide)
  have h₄ : b (start + 4) = slackValue y (secondSelector x y) :=
    writeBlock_at a start x y z 4 (by decide)
  have h₅ : b (start + 5) = slackValue z (thirdSelector x y z) :=
    writeBlock_at a start x y z 5 (by decide)
  simp only [clauseBlock, satisfies_cons, satisfies_nil, and_true, Triple.Holds,
    h₀, h₁, h₂, h₃, h₄, h₅, hcomp _ hx, hcomp _ hy, hcomp _ hz]
  exact blockValues_correct he

end Foucaud45946.PositiveExactOne
