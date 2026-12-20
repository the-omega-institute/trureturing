/- GID: D5/S3/StatisticalMechanics/CellularAutomata/Rule110/PeriodicColumns
   generality: G
   mirror-B: D5/B/S3/StatisticalMechanics/CellularAutomata/Rule110/PeriodicColumns
   mirror-E: none(waiver:periodic-rule-column-equivalence)
   anchors: []
   utility: none
   digest: Each bit column of an iterated Rule 110 word update evolves as a scalar periodic ring. -/

import Init.Data.BitVec.Lemmas

/-! Bit-sliced and scalar evolution on a nonempty periodic ring. -/

set_option autoImplicit false

namespace Rule110PeriodicColumns

def next {n : Nat} (cell : Fin (n + 1)) : Fin (n + 1) :=
  Fin.ofNat (n + 1) (cell.val + 1)

def prev {n : Nat} (cell : Fin (n + 1)) : Fin (n + 1) :=
  Fin.ofNat (n + 1) (cell.val + n)

def scalarStep {n : Nat} (row : Fin (n + 1) → Bool) (cell : Fin (n + 1)) : Bool :=
  (row cell || row (next cell)) && !(row (prev cell) && row cell && row (next cell))

def wordStep {n width : Nat} (row : Fin (n + 1) → BitVec width)
    (cell : Fin (n + 1)) : BitVec width :=
  (row cell ||| row (next cell)) &&& ~~~(row (prev cell) &&& row cell &&& row (next cell))

def evolve {α : Type} (step : α → α) (seed : α) : Nat → α
  | 0 => seed
  | t + 1 => step (evolve step seed t)

/-- Reading a column after any number of word updates gives the scalar state at that time. -/
theorem read_evolve :
    let read := fun (width : Nat) (column : Fin width) (word : BitVec width) =>
      word.getLsbD column.val
    ∀ (n width : Nat) (column : Fin width) (seed : Fin (n + 1) → BitVec width)
      (time : Nat) (cell : Fin (n + 1)),
      read width column (evolve wordStep seed time cell) =
        evolve scalarStep (fun j => read width column (seed j)) time cell := by
  intro read n width column seed time
  induction time with
  | zero =>
      intro cell
      rfl
  | succ t ih =>
      intro cell
      simp only [read, evolve, wordStep, scalarStep, BitVec.getLsbD_and, BitVec.getLsbD_or,
        BitVec.getLsbD_not, column.isLt, decide_true, Bool.true_and]
      dsimp only [read] at ih
      rw [ih cell, ih (next cell), ih (prev cell)]

end Rule110PeriodicColumns
