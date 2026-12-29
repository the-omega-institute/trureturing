/- GID: D5/S0/Computability/WordNetwork/BiTagTM0Tape
   generality: G
   mirror-B: none(waiver:unbounded-symbolic-proof)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Computability.TuringMachine.PostTuringMachine]
   utility: none
   digest: Finite list tapes denote native TM0 tapes and respect loading and instructions. -/

import Mathlib.Computability.TuringMachine.PostTuringMachine

namespace D5.S0.Computability.WordNetwork.BiTagTM0Ring

open Turing

/-- A finite representative of the two blank-extended sides of a TM0 tape.
Both lists start at the nearest neighbor. -/
structure TapeLists (Γ : Type) where
  left : List Γ
  head : Γ
  right : List Γ

def TapeLists.load (blank : Γ) : List Γ → TapeLists Γ
  | [] => ⟨[], blank, []⟩
  | a :: rest => ⟨[], a, rest⟩

def TapeLists.denote [Inhabited Γ] (t : TapeLists Γ) : Turing.Tape Γ :=
  ⟨t.head, ListBlank.mk t.left, ListBlank.mk t.right⟩

def TapeLists.act (blank : Γ) (t : TapeLists Γ) : TM0.Stmt Γ → TapeLists Γ
  | .write a => { t with head := a }
  | .move .left =>
    match t.left with
    | [] => ⟨[], blank, t.head :: t.right⟩
    | a :: rest => ⟨rest, a, t.head :: t.right⟩
  | .move .right =>
    match t.right with
    | [] => ⟨t.head :: t.left, blank, []⟩
    | a :: rest => ⟨t.head :: t.left, a, rest⟩

theorem denote_load [Inhabited Γ] (input : List Γ) :
    (TapeLists.load default input).denote = Turing.Tape.mk₁ input := by
  cases input <;>
    simp [TapeLists.load, TapeLists.denote, Turing.Tape.mk₁, Turing.Tape.mk₂, Turing.Tape.mk']

theorem denote_act [Inhabited Γ] (t : TapeLists Γ) (s : TM0.Stmt Γ) :
    (t.act default s).denote = match s with
      | .write a => t.denote.write a
      | .move d => t.denote.move d := by
  rcases t with ⟨left, head, right⟩
  cases s with
  | write a => rfl
  | move dir =>
    cases dir
    · cases left <;> simp [TapeLists.act, TapeLists.denote, Turing.Tape.move]
    · cases right <;> simp [TapeLists.act, TapeLists.denote, Turing.Tape.move]

end D5.S0.Computability.WordNetwork.BiTagTM0Ring
