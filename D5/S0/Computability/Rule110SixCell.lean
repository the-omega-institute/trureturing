/- GID: D5/S0/Computability/Rule110SixCell
   generality: I
   mirror-B: D5/B/S0/Computability/Rule110SixCell
   mirror-E: none(waiver:finite-rule110-six-cell)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S0/Computability/Rule110SixCell.image_mask_is_reachable; instance=D5/S0/Computability/Rule110SixCell.imageMask
   digest: Bit-sliced Rule 110 evaluation on the closed six-cell periodic ring. -/

import Lean

set_option autoImplicit false

namespace Rule110SixCell

abbrev State := Fin 64
abbrev Cell := Fin 6

def scalar (s : State) (j : Cell) : Bool :=
  let l := s.val.testBit ((j + 5 : Cell).val)
  let c := s.val.testBit j.val
  let r := s.val.testBit ((j + 1 : Cell).val)
  (c || r) && !(l && c && r)

def pack (row : Cell → Bool) : State :=
  Fin.ofNat 64 ((List.finRange 6).foldl
    (fun word j => if row j then word ||| (1 <<< j.val) else word) 0)

def step (s : State) : State := pack (scalar s)

def basis (j : Cell) : BitVec 64 :=
  (List.finRange 64).foldl (fun word s =>
    if s.val.testBit j.val then word ||| ((1 : BitVec 64) <<< s.val) else word) 0

def table (j : Cell) : BitVec 64 :=
  (basis j ||| basis (j + 1)) &&& ~~~(basis (j + 5) &&& basis j &&& basis (j + 1))

private theorem basis_column (s : State) (j : Cell) :
    (basis j).getLsbD s.val = s.val.testBit j.val := by
  have all : ∀ s : State, ∀ j : Cell, (basis j).getLsbD s.val = s.val.testBit j.val := by
    decide +kernel
  exact all s j

theorem table_column (s : State) (j : Cell) :
    (table j).getLsbD s.val = scalar s j := by
  rw [table]
  simp only [BitVec.getLsbD_and, BitVec.getLsbD_or, BitVec.getLsbD_not]
  simp only [basis_column]
  simp [scalar, s.isLt]

theorem decoded_column (s : State) : pack (fun j => (table j).getLsbD s.val) = step s := by
  rw [step, show (fun j => (table j).getLsbD s.val) = scalar s from funext (table_column s)]

def imageMask : BitVec 64 :=
  (List.finRange 64).foldl (fun mask s => mask ||| ((1 : BitVec 64) <<< (step s).val)) 0

def eden : List State :=
  (List.finRange 64).filter (fun s => !(List.finRange 64).any (fun t => step t == s))

theorem image_mask : imageMask = 0xFBDFB2EADF48F8C9 := by decide +kernel

theorem eden_list : eden = [1, 2, 4, 5, 8, 9, 10, 16, 17, 18, 20, 21, 23, 29, 32,
    34, 36, 40, 42, 43, 46, 53, 58] := by decide +kernel

theorem image_mask_is_reachable (s : State) :
    imageMask.getLsbD s.val = true ↔ ∃ t : State, step t = s := by
  have h : ∀ s : State, imageMask.getLsbD s.val = true ↔ ∃ t : State, step t = s := by
    decide +kernel
  exact h s

def orbit : Nat → State → State
  | 0, s => s
  | n + 1, s => orbit n (step s)

def cycleOne : List State := [7, 37, 55, 28, 22, 31, 49, 25, 61]
def cycleTwo : List State := [14, 11, 47, 56, 44, 62, 35, 50, 59]
def cycleOneNext : List State := [37, 55, 28, 22, 31, 49, 25, 61, 7]
def cycleTwoNext : List State := [11, 47, 56, 44, 62, 35, 50, 59, 14]
def afterTransient : List State := (List.finRange 64).map (orbit 64)
def basinSize (cycle : List State) : Nat :=
  (afterTransient.filter (fun s => cycle.contains s)).length

theorem cycle_transitions :
    step 0 = 0 ∧ cycleOne.map step = cycleOneNext ∧
      cycleTwo.map step = cycleTwoNext := by decide +kernel

theorem basin_sizes : basinSize [0] = 10 ∧ basinSize cycleOne = 27 ∧ basinSize cycleTwo = 27 := by
  decide +kernel

theorem basin_cover (s : State) : (orbit 64 s == 0) ||
    cycleOne.contains (orbit 64 s) || cycleTwo.contains (orbit 64 s) := by
  have all : ∀ s : State, ((orbit 64 s == 0) ||
      cycleOne.contains (orbit 64 s) || cycleTwo.contains (orbit 64 s)) = true := by
    decide +kernel
  exact all s

#print axioms table_column
#print axioms decoded_column
#print axioms image_mask
#print axioms eden_list
#print axioms cycle_transitions
#print axioms basin_sizes
#print axioms basin_cover

end Rule110SixCell
