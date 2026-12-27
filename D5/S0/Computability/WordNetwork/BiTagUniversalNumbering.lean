/- GID: D5/S0/Computability/WordNetwork/BiTagUniversalNumbering
   generality: G
   mirror-B: none(waiver:unbounded-symbolic-proof)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Computability.TuringMachine.StackTuringMachine]
   utility: none
   digest: Executable numbering for the four-track alphabet and a supplied closed list of source labels. -/

import D5.S0.Computability.WordNetwork.BiTagTM0Ring
import D5.S0.Computability.WordNetwork.BiTagUniversalSource
import Mathlib.Logic.Equiv.Option

namespace D5.S0.Computability.WordNetwork.BiTagUniversalNumbering

open Turing Turing.PartrecToTM2
open BiTagTM0Ring

private abbrev NativeAlphabet := BiTagUniversalSource.Alphabet

private def symbolIndex : Γ' ≃ Fin 4 where
  toFun
    | .consₗ => 0
    | .cons => 1
    | .bit0 => 2
    | .bit1 => 3
  invFun := ![.consₗ, .cons, .bit0, .bit1]
  left_inv a := by cases a <;> rfl
  right_inv := by decide

private def storeIndex : Option Γ' ≃ Fin 5 :=
  (Equiv.optionCongr symbolIndex).trans (finSuccEquiv 4).symm

private abbrev Tracks := Option Γ' × Option Γ' × Option Γ' × Option Γ'

private def tracksRepr : (K' → Option Γ') ≃ Tracks where
  toFun f := (f .main, f .rev, f .aux, f .stack)
  invFun a
    | .main => a.1
    | .rev => a.2.1
    | .aux => a.2.2.1
    | .stack => a.2.2.2
  left_inv f := by
    funext k
    cases k <;> rfl
  right_inv a := by
    rcases a with ⟨m, r, aux, s⟩
    rfl

private def pairIndex {α β : Type} {m n : Nat}
    (a : α ≃ Fin m) (b : β ≃ Fin n) : (α × β) ≃ Fin (m * n) :=
  (Equiv.prodCongr a b).trans finProdFinEquiv

/-- Number the bottom flag and each of the four independent slots. -/
def alphabetIndex : NativeAlphabet ≃ Fin 1250 :=
  pairIndex finTwoEquiv.symm
    (tracksRepr.trans (pairIndex storeIndex (pairIndex storeIndex (pairIndex storeIndex storeIndex))))

theorem alphabet_blank : alphabetIndex (default : NativeAlphabet) = 0 := by
  apply Fin.ext
  rfl

/-- Retain the real native initialization, including the bottom flag. -/
def numberedInput (e : Nat) : List (Fin 1250) :=
  (BiTagUniversalSource.inputTape e).map alphabetIndex

/-- The right observation includes the current cell, even if that cell
carries the bottom flag. -/
def readNumbered (t : TapeLists (Fin 1250)) : Option Nat :=
  BiTagUniversalSource.decodeOutput ((t.head :: t.right).map alphabetIndex.symm)

example {right : List NativeAlphabet} {y : Nat}
    (t : TapeLists (Fin 1250))
    (same : t.head :: t.right = right.map alphabetIndex)
    (result : BiTagUniversalSource.mainTrack (ListBlank.mk right) =
      ListBlank.mk ((trList [y]).map some).reverse) :
    readNumbered t = some y := by
  rw [readNumbered, same, List.map_map]
  have inverse : alphabetIndex.symm ∘ alphabetIndex = id := by
    funext a
    exact alphabetIndex.symm_apply_apply a
  rw [inverse, List.map_id]
  exact BiTagUniversalSource.decode_output result

/-- The list is executable data. Closure is checked separately against
every source transition. Duplicate labels may use the first index. -/
structure LabelList {Q : Type} (M : Source NativeAlphabet Q) (start : Q) where
  states : List Q
  starts : start ∈ states
  closed : ∀ {q a q' s}, q ∈ states → M q a = some (q', s) → q' ∈ states

private def indexOf [DecidableEq Q] (labels : List Q) (q : Q) (h : q ∈ labels) :
    Fin labels.length :=
  ⟨labels.idxOf q, List.idxOf_lt_length_of_mem h⟩

private theorem indexOf_reads [DecidableEq Q] (labels : List Q) (q : Q) (h : q ∈ labels) :
    labels[(indexOf labels q h).val] = q := by
  exact List.getElem_idxOf (List.idxOf_lt_length_of_mem h)

def LabelList.numberedStart {Q : Type} [DecidableEq Q] {M : Source NativeAlphabet Q}
    {start : Q} (S : LabelList M start) : Fin S.states.length :=
  indexOf S.states start S.starts

private def numberOp : TM0.Stmt NativeAlphabet → TM0.Stmt (Fin 1250)
  | .move d => .move d
  | .write a => .write (alphabetIndex a)

/-- Generate every transition by executing the native instruction on the
decoded letter and finding its successor in the supplied list. -/
def LabelList.numberedMachine {Q : Type} [DecidableEq Q] {M : Source NativeAlphabet Q}
    {start : Q} (S : LabelList M start) : Source (Fin 1250) (Fin S.states.length) :=
  fun i a =>
    match h : M S.states[i.val] (alphabetIndex.symm a) with
    | none => none
    | some (q', s) =>
      some (indexOf S.states q' (S.closed (List.getElem_mem _) h), numberOp s)

theorem LabelList.starts_exactly {Q : Type} [DecidableEq Q] {M : Source NativeAlphabet Q}
    {start : Q} (S : LabelList M start) : S.states.get S.numberedStart = start :=
  indexOf_reads S.states start S.starts

theorem LabelList.step_exactly {Q : Type} [DecidableEq Q] {M : Source NativeAlphabet Q}
    {start : Q} (S : LabelList M start) (i : Fin S.states.length) (a : NativeAlphabet) :
    (S.numberedMachine i (alphabetIndex a)).map (fun (j, op) => (S.states[j.val], op)) =
      (M S.states[i.val] a).map (fun (q', op) => (q', numberOp op)) := by
  rw [LabelList.numberedMachine]
  split
  · rename_i observed
    have stopped : M S.states[i.val] a = none := by
      simpa only [Equiv.symm_apply_apply] using observed
    simp only [stopped, Option.map_none]
  · rename_i q' op observed
    have continued : M S.states[i.val] a = some (q', op) := by
      simpa only [Equiv.symm_apply_apply] using observed
    simp only [continued, Option.map_some, indexOf_reads]

/-- Given the actual input-independent label list, obtain the exact finite
table for the ring runner and the initial ring for the encoded query. -/
def LabelList.clockwiseTable {Q : Type} [DecidableEq Q] {M : Source NativeAlphabet Q}
    {start : Q} (S : LabelList M start) :
    BiTagClockwise.Table (letters 1250) (controls 1250 S.states.length) :=
  table (alphabetIndex default) S.numberedMachine

def LabelList.loadQuery {Q : Type} [DecidableEq Q] {M : Source NativeAlphabet Q}
    {start : Q} (S : LabelList M start) (e : Nat) :
    BiTagClockwise.Config (letters 1250) (controls 1250 S.states.length) :=
  load (alphabetIndex default) S.numberedStart (numberedInput e)

end D5.S0.Computability.WordNetwork.BiTagUniversalNumbering
