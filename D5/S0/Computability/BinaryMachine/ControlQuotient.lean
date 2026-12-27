/- GID: D5/S0/Computability/BinaryMachine/ControlQuotient
   generality: G
   mirror-B: D5/B/S0/Computability/BinaryMachine/ControlQuotient
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S0/Rewriting/TypedSKSharedLoop.loop_run; instance=D5/S0/Rewriting/TypedSKSharedLoop.certificate
   digest: Checked finite control quotients preserve the complete tape observation at every fuel. -/

import D5.S0.Computability.BinaryMachine.Machine
import Lean.Elab.Tactic.Omega

set_option autoImplicit false

namespace D5.S0.Computability.BinaryMachine.ControlQuotient

open Complexity (Machine Symbol Tape Instruction)

/-- A control quotient on a successor-closed live domain. The start state is
live and maps to class zero. Each class index has an original row source whose
instructions match those of the live states mapped to that index after mapping
successors to classes. A row source may lie outside the live domain, and a
class index may have no live preimage. -/
structure QuotientTable (m : Machine) (last : Nat) where
  live : Fin (m.states + 1) → Prop
  image : Fin (m.states + 1) → Fin (last + 1)
  representative : Fin (last + 1) → Fin (m.states + 1)
  startLive : live m.start
  startZero : image m.start = 0
  closed : ∀ q, live q → ∀ a, ∀ w d next, m.code q a = .step w d next → live next
  agrees : ∀ q, live q → ∀ a,
    (m.code (representative (image q)) a).mapState image = (m.code q a).mapState image

/-- Read the original instruction at the representative and relabel its successor. -/
def quotientMachine {last : Nat} (m : Machine) (table : QuotientTable m last) : Machine where
  states := last
  start := table.image m.start
  code q a := (m.code (table.representative q) a).mapState table.image

/-- Agreement on a successor-closed domain suffices for exact same-fuel execution. -/
theorem run_eq (last : Nat) (m : Machine) (table : QuotientTable m last)
    (fuel : Nat) (q : Fin (m.states + 1)) (t : Tape) (hq : table.live q) :
    Complexity.run (quotientMachine m table) fuel ⟨table.image q, t⟩ =
      Complexity.run m fuel ⟨q, t⟩ := by
  induction fuel generalizing q t with
  | zero => rfl
  | succ n ih =>
    simp only [Complexity.run, quotientMachine, table.agrees q hq]
    cases hs : m.code q t.read with
    | halt b => rfl
    | step w d next =>
      exact ih next ((t.write w).move d) (table.closed q hq t.read w d next hs)

/-- An in-range class number marks a live state. Out-of-range numbers are ignored. -/
structure Candidate (m : Machine) (last : Nat) where
  classNumber : Fin (m.states + 1) → Nat
  representative : Fin (last + 1) → Fin (m.states + 1)

namespace Candidate

/-- Read 128 entries per page, with 12 bits for a class and 16 bits for a representative. -/
def ofPages {m : Machine} {last : Nat} (classPage repPage : Nat → Nat) : Candidate m last where
  classNumber q := Nat.shiftRight (classPage (q.val / 128)) (12 * (q.val % 128)) % 4096
  representative c :=
    let x := Nat.shiftRight (repPage (c.val / 128)) (16 * (c.val % 128)) % 65536
    ⟨x % (m.states + 1), Nat.mod_lt _ (Nat.succ_pos _)⟩

variable {m : Machine} {last : Nat} (candidate : Candidate m last)

abbrev live (q : Fin (m.states + 1)) : Prop := candidate.classNumber q < last + 1

def image (q : Fin (m.states + 1)) : Fin (last + 1) :=
  if h : candidate.live q then ⟨candidate.classNumber q, h⟩ else 0

private def successorOK : Instruction (m.states + 1) → Bool
  | .halt _ => true
  | .step _ _ q => decide (candidate.live q)

private def edgeOK (q : Fin (m.states + 1)) (a : Symbol) : Bool :=
  let i := m.code q a
  candidate.successorOK i &&
    (if q = candidate.representative (candidate.image q) then true
     else decide ((m.code (candidate.representative (candidate.image q)) a).mapState
       candidate.image = i.mapState candidate.image))

/-- Check closure and representative agreement on each of the four scanned symbols. -/
def rowOK (n : Nat) : Bool :=
  if h : n < m.states + 1 then
    let q : Fin (m.states + 1) := ⟨n, h⟩
    if candidate.live q then
      candidate.edgeOK q .blank && candidate.edgeOK q (.bit false) &&
        candidate.edgeOK q (.bit true) && candidate.edgeOK q .sep
    else true
  else false

end Candidate

/-- A checked interval splits into adjacent intervals or a bounded Boolean computation. -/
inductive Checked (rows : Nat → Bool) : Nat → Nat → Prop where
  | block (lo width : Nat) (h : (List.range width).all (fun i => rows (lo + i)) = true) :
      Checked rows lo width
  | join (lo left right : Nat) (h₁ : Checked rows lo left) (h₂ : Checked rows (lo + left) right) :
      Checked rows lo (left + right)

private theorem checked_at {rows : Nat → Bool} {lo width : Nat} (h : Checked rows lo width) :
    ∀ i, i < width → rows (lo + i) = true := by
  induction h with
  | block lo width yes =>
    exact fun i hi => List.all_eq_true.mp yes i (List.mem_range.mpr hi)
  | join lo left right _ _ leftOK rightOK =>
    intro i hi
    by_cases h : i < left
    · exact leftOK i h
    · have eq : lo + i = lo + left + (i - left) := by omega
      rw [eq]
      exact rightOK (i - left) (by omega)

private theorem checked_edge {m : Machine} {last : Nat} (candidate : Candidate m last)
    (rows : Checked candidate.rowOK 0 (m.states + 1))
    (q : Fin (m.states + 1)) (hq : candidate.live q) (a : Symbol) :
    candidate.edgeOK q a = true := by
  have row := checked_at rows q.val q.isLt
  simp only [Nat.zero_add, Candidate.rowOK, dite_eq_left q.isLt, Fin.eta, if_pos hq,
    Bool.and_eq_true] at row
  cases a with
  | blank => exact row.1.1.1
  | bit b =>
    cases b
    · exact row.1.1.2
    · exact row.1.2
  | sep => exact row.2

/-- Turn full row evidence and the two start-state checks into a control quotient. -/
def certify {m : Machine} {last : Nat} (candidate : Candidate m last)
    (rows : Checked candidate.rowOK 0 (m.states + 1))
    (startLive : candidate.live m.start) (startZero : candidate.image m.start = 0) :
    QuotientTable m last where
  live := candidate.live
  image := candidate.image
  representative := candidate.representative
  startLive := startLive
  startZero := startZero
  closed := by
    intro q hq a w d next hs
    have h := checked_edge candidate rows q hq a
    simp only [Candidate.edgeOK, Bool.and_eq_true, hs, Candidate.successorOK, decide_eq_true_eq] at h
    exact h.1
  agrees := by
    intro q hq a
    by_cases eq : q = candidate.representative (candidate.image q)
    · rw [← eq]
    · have h := checked_edge candidate rows q hq a
      simp only [Candidate.edgeOK, Bool.and_eq_true, if_neg eq, decide_eq_true_eq] at h
      exact h.2

end D5.S0.Computability.BinaryMachine.ControlQuotient
