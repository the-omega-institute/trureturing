/- GID: D5/S1/Words/DihedralTernaryCounterexample
   generality: I
   mirror-B: D5/B/S1/Words/DihedralTernaryCounterexample
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S1/Words/DihedralTernaryCounterexample.claim; result=D5/S1/Words/DihedralTernaryCounterexample.result; claim=D5/S1/Words/DihedralTernaryCounterexample.claim
   digest: The even word 00011022 refutes Conjecture 2 on ternary dihedral shuffle squares. -/

import Mathlib.Algebra.Group.Nat.Even
import Mathlib.Data.Fintype.Pi
import Mathlib.Data.List.Basic
import Mathlib.GroupTheory.SpecificGroups.Dihedral

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S1.Words.DihedralTernaryCounterexample

/-- Rotations and reflections act on the zero-based positions of a half-word. -/
def dihedralPosition {n : Nat} (g : DihedralGroup n) (i : Fin n) : Nat :=
  match g with
  | .r k => (k + (i.val : ZMod n)).val
  | .sr k => (-(k + (i.val : ZMod n))).val

/-- A split assigns each occurrence to one of two ordered subsequences.
Both lengths are checked before comparing the letters. At an index in
`Fin n`, the dihedral residue lies below `n`, so the default is unreachable. -/
def IsDihedralShuffleSquare (word : List (Fin 3)) : Prop :=
  ∃ n : Nat, ∃ side : Fin word.length → Bool,
    let left := ((List.finRange word.length).filter side).map word.get
    let right := ((List.finRange word.length).filter (fun i => !side i)).map word.get
    left.length = n ∧ right.length = n ∧ ∃ g : DihedralGroup n,
      (∀ i : Fin n, left.getD i.val 0 = right.getD (dihedralPosition g i) 0) ∨
      (∀ i : Fin n, right.getD i.val 0 = left.getD (dihedralPosition g i) 0)

/-- Conjecture 2 of Grytczuk, Pawlik and Pleszczyński. -/
def claim : Prop :=
  ∀ word : List (Fin 3), (∀ a : Fin 3, Even (word.count a)) →
    IsDihedralShuffleSquare word

set_option maxRecDepth 10000 in
/-- Every Boolean assignment of the eight positions and every dihedral motion
fail a letter comparison when both subsequences have length four. -/
private theorem no_four_split :
    let word : List (Fin 3) := [0, 0, 0, 1, 1, 0, 2, 2]
    ∀ side : Fin 8 → Bool,
      let left := ((List.finRange 8).filter side).map word.get
      let right := ((List.finRange 8).filter (fun i => !side i)).map word.get
      left.length = 4 → right.length = 4 →
      ∀ g : DihedralGroup 4,
        ¬ ((∀ i : Fin 4, left.getD i.val 0 = right.getD (dihedralPosition g i) 0) ∨
           (∀ i : Fin 4, right.getD i.val 0 = left.getD (dihedralPosition g i) 0)) := by
  decide

theorem result : ¬ claim := by
  intro h
  let word : List (Fin 3) := [0, 0, 0, 1, 1, 0, 2, 2]
  have evenCount : ∀ a : Fin 3, Even (word.count a) := by
    decide
  obtain ⟨n, side, hleft, hright, g, hmatch⟩ := h word evenCount
  have total : (((List.finRange word.length).filter side).map word.get).length +
      (((List.finRange word.length).filter (fun i => !side i)).map word.get).length =
      word.length := by
    simp only [List.length_map]
    simpa only [List.length_finRange]
      using (List.length_eq_length_filter_add (l := List.finRange word.length) side).symm
  rw [hleft, hright] at total
  have hn : n = 4 := by
    change n + n = 8 at total
    omega
  cases hn
  exact no_four_split side hleft hright g hmatch

end D5.S1.Words.DihedralTernaryCounterexample
