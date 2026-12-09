/- GID: D5/S3/Geometry/AngularReadouts/FiniteControlBitScan
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/FiniteControlBitScan
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A binary finite-state scan compiles to a one-tape machine that reads each bit once and halts on the first blank. The local-instruction count is exactly one plus the input length. -/
import Mathlib.Data.Fintype.EquivFin
import D5.S0.Computability.BinaryMachine.Classes

namespace D5.S3.Geometry.AngularReadouts.FiniteControlBitScan
set_option autoImplicit false

open Complexity
variable {Q : Type} [Fintype Q]

private noncomputable def number (start : Q) : Q ≃ Fin (Fintype.card Q-1+1) :=
  (Fintype.equivFin Q).trans (finCongr (by have := Fintype.card_pos_iff.mpr ⟨start⟩; omega))

noncomputable def machine (start : Q) (next : Q → Bool → Q) (accept : Q → Bool) : Complexity.Machine :=
  let num := number start
  { states := Fintype.card Q-1, start := num start
    code := fun q a => match a with
      | .bit b => .step (.bit b) .right (num (next (num.symm q) b))
      | .blank => .halt (accept (num.symm q))
      | .sep => .halt false }

private theorem scan (start : Q) (next : Q → Bool → Q) (accept : Q → Bool)
    (q : Q) (xs : List Bool) (left : List Symbol) :
    ∃ t, run (machine start next accept) (xs.length+1) ⟨number start q,⟨left,xs.map Symbol.bit⟩⟩=
      some (accept (xs.foldl next q),t) := by
  induction xs generalizing q left with
  | nil =>
    refine ⟨⟨left,[]⟩,?_⟩
    simp [run,machine,Tape.read]
  | cons b xs ih =>
    obtain ⟨t,h⟩ := ih (next q b) (.bit b::left)
    refine ⟨t,?_⟩
    simpa [run,machine,Tape.read,Tape.write,Tape.move] using h

private theorem too_short (start : Q) (next : Q → Bool → Q) (accept : Q → Bool)
    (q : Q) (xs : List Bool) (left : List Symbol) (fuel : ℕ) (short : fuel≤xs.length) :
    run (machine start next accept) fuel ⟨number start q,⟨left,xs.map Symbol.bit⟩⟩=none := by
  induction fuel generalizing xs q left with
  | zero => rfl
  | succ fuel ih =>
    cases xs with
    | nil => simp at short
    | cons b xs =>
      have h := ih (next q b) xs (.bit b::left) (by simpa using short)
      simpa [run,machine,Tape.read,Tape.write,Tape.move] using h

theorem exact_time (start : Q) (next : Q → Bool → Q) (accept : Q → Bool) (xs : List Bool) :
    (∃ t, runInput (machine start next accept) (xs.length+1) xs=some (accept (xs.foldl next start),t)) ∧
    (∀ fuel≤xs.length, runInput (machine start next accept) fuel xs=none) :=
  ⟨scan start next accept start xs [],fun fuel h => too_short start next accept start xs [] fuel h⟩

theorem in_p (start : Q) (next : Q → Bool → Q) (accept : Q → Bool) :
    InP (fun xs => accept (xs.foldl next start)=true) := by
  let T := machine start next accept
  refine ⟨T,⟨1,1,fun xs => ?_⟩,fun xs => ?_⟩
  · obtain ⟨t,h⟩ := (exact_time start next accept xs).1
    exact ⟨_,_,t,by simp [powerBound_eq],h⟩
  · obtain ⟨t,h⟩ := (exact_time start next accept xs).1
    constructor
    · intro ok
      rw [ok] at h
      exact ⟨_,_,h⟩
    · rintro ⟨n,t',hr⟩
      exact congrArg Prod.fst (run_deterministic T (initial T xs) h hr)


end D5.S3.Geometry.AngularReadouts.FiniteControlBitScan
