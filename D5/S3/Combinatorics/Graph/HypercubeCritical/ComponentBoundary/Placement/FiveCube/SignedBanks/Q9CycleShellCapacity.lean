module

import Mathlib.Tactic.IntervalCases

/-!
# Chosen-side capacity of the complementary eight-cycle

A vertex has a four-bit transverse bank and a five-bit free word, with the free
bits in the low positions. Chosen vertices have even total parity.
-/

@[expose] public section

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9CycleShellCapacity

/-- A ternary label for the five even weight-four free words. -/
abbrev Label := Fin 243

inductive Anchor where
  | omit5 | omit10 | omit15

def inCycle (bank : Nat) : Bool := [0, 1, 2, 5, 10, 13, 14, 15].contains bank

def mixed : Anchor → Nat → Bool
  | .omit5, bank => [0, 10, 15].contains bank
  | .omit10, bank => [0, 5, 15].contains bank
  | .omit15, bank => [0, 5, 10].contains bank

def oddBits (width word : Nat) : Bool :=
  (List.range width).countP word.testBit % 2 == 1

def chosenParity (bank word : Nat) : Bool := oddBits 4 bank == oddBits 5 word

/-- The repeated chosen sheets each occur in four cycle banks. -/
theorem cycle_parity_counts :
    (List.range 16).countP (fun bank => inCycle bank && chosenParity bank 0) = 4 ∧
    (List.range 16).countP (fun bank => inCycle bank && chosenParity bank 1) = 4 := by
  decide +kernel

def freeSteps : List Nat := [1, 2, 4, 8, 16]
def transverseSteps : List Nat := [1, 2, 4, 8]

/-- Both on and off the cycle, two transverse neighbors lie on the cycle. -/
theorem cycle_neighbour_count (bank : Fin 16) :
    transverseSteps.countP (fun step => inCycle (bank.val ^^^ step)) = 2 := by
  have h : (List.range 16).all
      (fun b => transverseSteps.countP (fun step => inCycle (b ^^^ step)) == 2) = true := by
    decide +kernel
  exact beq_iff_eq.mp (List.all_eq_true.mp h _ (List.mem_range.mpr bank.isLt))

/-- The low-to-high ternary digits are the coefficients on 15, 23, 27, 29, 30.
They are residues in `{0, 1, 2}`, where 2 represents `-1`. -/
def shellCoeff (code word : Nat) : Nat :=
  match word with
  | 15 => code % 3
  | 23 => code / 3 % 3
  | 27 => code / 9 % 3
  | 29 => code / 27 % 3
  | 30 => code / 81 % 3
  | _ => 0

/-- Free Huang row modulo three, using the parity of the lower free bits for its sign. -/
def freeRow (code word : Nat) : Nat :=
  (freeSteps.foldl (fun sum step =>
    sum + (if oddBits 5 (word &&& (step - 1)) then 2 else 1) *
      shellCoeff code (word ^^^ step)) 0) % 3

def freeWords : List Nat := List.range 32

def wordMask (p : Nat → Bool) : Nat :=
  freeWords.foldl (fun mask word => if p word then mask ||| (1 <<< word) else mask) 0

/-- Bit `word` records membership in U on even words and in V on odd words. -/
def chosenFreeMask (code : Nat) : Nat :=
  wordMask (fun word => if oddBits 5 word then freeRow code word != 0
    else shellCoeff code word != 0)

def freeDegree (mask word : Nat) : Nat :=
  freeSteps.countP (fun step => mask.testBit (word ^^^ step))

/-- On the opposite parity, the two chosen transverse neighbors have identical
membership and cancel modulo two. Within a cycle bank, the remaining parity
is the parity of the chosen free-neighbor count. -/
def oppositeFreeMask (chosen : Nat) : Nat :=
  wordMask (fun word => freeDegree chosen word % 2 == 1)

def chosenAt (code bank word : Nat) : Bool :=
  inCycle bank && chosenParity bank word && (chosenFreeMask code).testBit word

def oppositeAt (code bank word : Nat) : Bool :=
  inCycle bank && !chosenParity bank word &&
    (oppositeFreeMask (chosenFreeMask code)).testBit word

def cubicOnChosen (chosen opposite : Nat) : Bool :=
  freeWords.all (fun word => !chosen.testBit word ||
    freeDegree opposite word + (if opposite.testBit word then 2 else 0) == 3)

/-- The degree-three test at the selected vertices of each of the two repeated sheets. -/
def chosenCubic (code : Nat) : Bool :=
  let chosen := chosenFreeMask code
  cubicOnChosen chosen (oppositeFreeMask chosen)

def freePairSteps : List Nat := [3, 5, 9, 17, 6, 10, 18, 12, 20, 24]

/-- A cycle bank excludes same vertices, free neighbors of opposite vertices,
and the ten two-free-bit shifts of chosen vertices. -/
def freeBlocked (chosen opposite : Nat) : Nat :=
  wordMask (fun word => chosen.testBit word || freeDegree opposite word != 0 ||
    freePairSteps.any (fun step => chosen.testBit (word ^^^ step)))

/-- Every bank has transverse neighbors in the cycle. The transverse exclusions
are the opposite vertices at the same free word and the chosen vertices shifted
in free bit 0. -/
def transverseBlocked (chosen opposite : Nat) : Nat :=
  wordMask (fun word => opposite.testBit word || chosen.testBit (word ^^^ 1))

def blockedInBank (anchor : Anchor) (free transverse bank : Nat) : Nat :=
  if inCycle bank then
    if mixed anchor bank then free ||| transverse else 2^32 - 1
  else transverse

/-- The available chosen vertices of the second color. -/
def allowedAt (anchor : Anchor) (code bank word : Nat) : Bool :=
  let chosen := chosenFreeMask code
  let opposite := oppositeFreeMask chosen
  chosenParity bank word &&
    !(blockedInBank anchor (freeBlocked chosen opposite) (transverseBlocked chosen opposite)
      bank).testBit word

def freeOccupancy (code : Nat) : Nat := freeWords.countP (chosenFreeMask code).testBit

def capacityWithMasks (anchor : Anchor) (chosen opposite : Nat) (size : Nat) : Nat :=
  let free := freeBlocked chosen opposite
  let transverse := transverseBlocked chosen opposite
  -- Four cycle banks have each transverse parity.
  4 * size + (List.range 16).foldl (fun total bank =>
    let blocked := blockedInBank anchor free transverse bank
    total + freeWords.countP (fun word => chosenParity bank word && !blocked.testBit word)) 0

/-- The number of first-color chosen vertices plus the available chosen vertices
of the second color. -/
def capacity (anchor : Anchor) (code : Nat) : Nat :=
  let chosen := chosenFreeMask code
  capacityWithMasks anchor chosen (oppositeFreeMask chosen) (freeWords.countP chosen.testBit)

private def checkLabel (code : Nat) : Bool :=
  let chosen := chosenFreeMask code
  let size := freeWords.countP chosen.testBit
  let opposite := oppositeFreeMask chosen
  size % 3 == 0 &&
    (code == 0 || !cubicOnChosen chosen opposite ||
      (capacityWithMasks .omit5 chosen opposite size <= 110 &&
       capacityWithMasks .omit10 chosen opposite size <= 110 &&
       capacityWithMasks .omit15 chosen opposite size <= 110))

private def checkBatch (start : Nat) : Bool := (List.range' start 27).all checkLabel

set_option maxRecDepth 4096

set_option maxHeartbeats 8000000 in
private theorem batch0 : checkBatch 0 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem batch1 : checkBatch 27 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem batch2 : checkBatch 54 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem batch3 : checkBatch 81 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem batch4 : checkBatch 108 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem batch5 : checkBatch 135 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem batch6 : checkBatch 162 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem batch7 : checkBatch 189 = true := by decide +kernel

set_option maxHeartbeats 8000000 in
private theorem batch8 : checkBatch 216 = true := by decide +kernel

private theorem checked (label : Label) : checkLabel label.val = true := by
  have hbatch (i : Nat) (hi : i < 9) : checkBatch (27 * i) = true := by
    interval_cases i
    · exact batch0
    · exact batch1
    · exact batch2
    · exact batch3
    · exact batch4
    · exact batch5
    · exact batch6
    · exact batch7
    · exact batch8
  have hlt := label.isLt
  have hi : label.val / 27 < 9 := by omega
  apply List.all_eq_true.mp (hbatch (label.val / 27) hi) label.val
  rw [List.mem_range'_1]
  omega

/-- The balanced-edge divisibility filter holds for all five-digit shell labels. -/
theorem freeOccupancy_mod_three (label : Label) : freeOccupancy label.val % 3 = 0 :=
  beq_iff_eq.mp (Bool.and_eq_true_iff.mp (checked label)).1

/-- Every nonzero shell label that is cubic on the chosen side has joint chosen
capacity at most 110 for each of the three mixed triples through bank zero. -/
theorem capacity_le_110 (label : Label) (anchor : Anchor)
    (hnonzero : label.val ≠ 0) (hcubic : chosenCubic label.val = true) :
    capacity anchor label.val ≤ 110 := by
  have h := (Bool.and_eq_true_iff.mp (checked label)).2
  change (label.val == 0 || !chosenCubic label.val ||
    (decide (capacity .omit5 label.val ≤ 110) &&
     decide (capacity .omit10 label.val ≤ 110) &&
     decide (capacity .omit15 label.val ≤ 110))) = true at h
  have hzero : (label.val == 0) = false := beq_eq_false_iff_ne.mpr hnonzero
  simp only [hzero, hcubic, Bool.not_true, Bool.false_or] at h
  cases anchor with
  | omit5 => exact of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).1
  | omit10 => exact of_decide_eq_true (Bool.and_eq_true_iff.mp (Bool.and_eq_true_iff.mp h).1).2
  | omit15 => exact of_decide_eq_true (Bool.and_eq_true_iff.mp h).2

/-- The upper bound is attained for each mixed triple by the same shell label. -/
theorem capacity_attained (anchor : Anchor) :
    chosenCubic 108 = true ∧ capacity anchor 108 = 110 := by
  cases anchor <;> decide +kernel

#print axioms cycle_neighbour_count
#print axioms cycle_parity_counts
#print axioms freeOccupancy_mod_three
#print axioms capacity_le_110
#print axioms capacity_attained

end Q9CycleShellCapacity
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
