/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9ThirteenCase27WordCapacity
   generality: G
   mirror-B: none(waiver:covered-by-q9-thirteen-case27-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite free-axis orbit capacities contradict the cubic pair sizes. -/

import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenCase27Incidence
import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenRankOneCapacity
import Mathlib.Data.List.Permutation

/-! A finite capacity calculation for the two Case 27 leaf profiles.
Only opposite vertices in transverse bank zero are needed in the diagonal profile. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThirteenCase27WordCapacity

open Q9SharedContactCNF (Word)
open Q9FourteenCounterCounts (chosenWords bankWords)
open Q9MonochromaticProfiles (Mask)
open Q9ThirteenCase27Factors (redMode)
open Q9ThirteenCase27LeafProfiles (axialProfile diagonalProfile)
open Q9ThirteenCase43LeafCounts (Pair)
open private markFrom mark axes chosenDisplacements from D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9ThirteenRankOneCapacity

private def indices : List (Fin 5) := List.finRange 5
private def leafWord (i : Fin 5) : BitVec 5 := 31 ^^^ BitVec.ofNat 5 (2 ^ i.val)
private def pairWord (i j : Fin 5) : BitVec 5 := leafWord i ^^^ BitVec.ofNat 5 (2 ^ j.val)

private def mode (xs : List Pair) (p : Mask) (i : Fin 5) : ZMod 3 :=
  let a := xs.getD i.val (0, 0)
  redMode a.1 a.2 p

private def word (p : Mask) (u : BitVec 5) : Word :=
  BitVec.ofNat 9 (32 * p.val + u.toNat)

private def oddFree (xs : List Pair) (p : Mask) : List (BitVec 5) :=
  (if (indices.map (mode xs p)).sum ≠ 0 then [31] else []) ++
    indices.flatMap fun i => indices.filterMap fun j =>
      if i < j ∧ mode xs p i ≠ mode xs p j then some (pairWord i j) else none

private def evenFree (xs : List Pair) (p : Mask) : List (BitVec 5) :=
  (indices.filter fun i => decide (mode xs p i ≠ 0)).map leafWord

/-- The exact chosen red words read from the two signed fields. -/
def chosenRed (xs : List Pair) : List Word :=
  (List.finRange 16).flatMap fun p =>
    let support := if (BitVec.ofNat 4 p.val).cpop.toNat % 2 == 1 then oddFree xs p else evenFree xs p
    support.map (word p)

private def chosenBits (xs : List Pair) : Nat := (chosenRed xs).foldl mark 0

/-- In bank zero an odd number of chosen neighbours forces an opposite red vertex. -/
def oppositeZero (xs : List Pair) : List Word :=
  let bits := chosenBits xs
  (bankWords 0).filter fun v =>
    (axes.countP fun d => bits.testBit (v ^^^ d).toNat) % 2 == 1

private def blueMasks : List Nat := [0, 1, 3, 7, 8, 9, 11, 12, 13, 14, 15]
private def mixedMasks : List Nat := [0, 3, 12]

/-- Capacity after forbidden chosen contacts and the transverse edges from bank zero.
Membership in a blue mixed bank also requires clearance in all three mixed banks. -/
def availableBlueWith (blue mixed : List Nat) (xs : List Pair) : List Word :=
  let forbidden := (oppositeZero xs).foldl (markFrom (axes.drop 5))
    ((chosenRed xs).foldl (markFrom chosenDisplacements) 0)
  chosenWords.filter fun v =>
    let p := v.toNat / 32
    blue.contains p && !forbidden.testBit v.toNat &&
      (!mixed.contains p ||
        mixed.all fun q => !forbidden.testBit (32 * q + v.toNat % 32))

/-- The Case 27 instance of the common blue capacity. -/
def availableBlue (xs : List Pair) : List Word := availableBlueWith blueMasks mixedMasks xs

private def axial : List Pair := [(0, 0), (1, 0), (-1, 0), (0, 1), (0, -1)]
private def diagonal : List Pair := [(0, 0), (1, 1), (1, -1), (-1, 1), (-1, -1)]

set_option maxRecDepth 20000 in
set_option maxHeartbeats 0 in
-- The certificate evaluates the ordered representatives of the five leaf labels.
private theorem check_axial :
    (axial.permutations'.all fun xs => decide ((chosenRed xs).length = 30)) = true := by
  decide +kernel

private def capacity (xs : List Pair) : Bool :=
  decide ((chosenRed xs).length + (availableBlue xs).length ≤ 127)

set_option maxRecDepth 30000 in
set_option maxHeartbeats 0 in
-- Evaluate the full five-axis orbit of the one remaining profile.
private theorem check_diagonal :
    (diagonal.permutations'.all capacity) = true := by
  decide +kernel

theorem axial_card {xs : List Pair} (h : (xs : Multiset Pair) = axialProfile) :
    (chosenRed xs).length = 30 := by
  have hp : xs.Perm axial := Multiset.coe_eq_coe.mp h
  exact of_decide_eq_true (List.all_eq_true.mp check_axial _ (List.mem_permutations'.mpr hp))

theorem diagonal_capacity {xs : List Pair} (h : (xs : Multiset Pair) = diagonalProfile) :
    (chosenRed xs).length + (availableBlue xs).length ≤ 127 := by
  have hp : xs.Perm diagonal := Multiset.coe_eq_coe.mp h
  exact of_decide_eq_true (List.all_eq_true.mp check_diagonal _ (List.mem_permutations'.mpr hp))

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9ThirteenCase27WordCapacity
