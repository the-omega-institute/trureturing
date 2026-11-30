import D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9SevenShellCapacity
import Batteries.Tactic.OpenPrivate

/-! A six-bank rank-one shell has room for at most 127 chosen vertices when
only two of its banks are mixed and an exterior bank is unoccupied. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
namespace Q9SixShellCapacity

open Q9CycleShellCapacity (Label chosenFreeMask freeWords chosenParity)
open Q9SevenShellCapacity (chosenAtOn chosenDegreeOn allowedAtOn neighborCount)
set_option linter.style.longLine false
open private chosenWithMask chosenCount cachedOpposite oppositeMasks packedAllowedMasks
  bankCapacityMask_bit cachedDegree_eq from
  D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.FiveCube.SignedBanks.Q9SevenShellCapacity
set_option linter.style.longLine true

/-- The three parallel edges in the six-bank orbit, with an endpoint at zero. -/
def inSix (p : Nat) : Bool := [0, 1, 6, 7, 10, 11].contains p

def slots (label : Nat) (p : Nat) : Nat :=
  freeWords.countP (allowedAtOn inSix label p)

def exteriorSlots (count : Nat → Nat) : Nat :=
  ((List.range 16).map fun p => if inSix p then 0 else count p).sum

private def packedSlots (masks : Array Nat) (p : Nat) : Nat :=
  freeWords.countP ((masks[p]?.getD 0).testBit)

private theorem packedSlots_eq (label p : Nat) (hp : p < 16) :
    packedSlots (packedAllowedMasks inSix (chosenFreeMask label)
      (oppositeMasks inSix (chosenFreeMask label))) p = slots label p := by
  unfold packedSlots slots
  apply List.countP_congr
  intro u hu
  have hut : u < 32 := List.mem_range.mp hu
  simp only [packedAllowedMasks, Array.getElem?_ofFn, hp, dite_true, Option.getD_some]
  rw [bankCapacityMask_bit inSix _ _ ⟨p, hp⟩ ⟨u, hut⟩, cachedDegree_eq inSix label _ _ hp hut]
  rfl

private def witness (label : Nat) : Nat :=
  ([
    512, 15, 15, 23, 39, 63, 23, 63, 39, 27, 63, 43, 51, 39, 43, 63,
    512, 39, 27, 43, 63, 63, 39, 512, 51, 43, 39, 29, 45, 63, 63, 39,
    512, 53, 45, 39, 57, 45, 43, 51, 512, 27, 53, 29, 512, 63, 43, 512,
    512, 15, 63, 51, 512, 23, 29, 63, 45, 53, 39, 45, 63, 512, 39, 63,
    512, 43, 51, 23, 512, 512, 63, 15, 57, 43, 45, 53, 512, 29, 51, 27,
    512, 30, 63, 46, 54, 39, 46, 63, 512, 39, 63, 512, 43, 51, 23, 512,
    512, 63, 15, 58, 43, 46, 54, 512, 30, 51, 27, 512, 60, 45, 46, 54,
    512, 30, 53, 29, 512, 57, 29, 512, 512, 23, 27, 29, 29, 15, 58, 512,
    30, 30, 15, 30, 512, 27, 23, 63, 512, 45, 53, 23, 512, 512, 63, 15,
    512, 63, 15, 23, 23, 15, 63, 15, 15, 57, 27, 512, 512, 23, 29, 27,
    27, 15, 30, 46, 63, 63, 39, 512, 54, 46, 39, 58, 46, 43, 51, 512,
    27, 54, 30, 512, 63, 43, 512, 512, 15, 63, 51, 512, 23, 63, 45, 512,
    512, 15, 63, 53, 512, 23, 57, 512, 27, 27, 15, 27, 512, 29, 23, 512,
    15, 63, 63, 15, 15, 23, 15, 23, 60, 46, 45, 53, 512, 29, 54, 30,
    512, 58, 30, 512, 512, 23, 27, 30, 30, 15, 57, 512, 29, 29, 15, 29,
    512, 27, 23] : List Nat).getD label 512

private def test (label : Nat) : Bool :=
  if label = 0 then true else
    let mask := chosenFreeMask label
    let opposite := oppositeMasks inSix mask
    let x := witness label
    if x < 512 then
      chosenWithMask inSix mask (x / 32) (x % 32) &&
        (neighborCount (cachedOpposite opposite) (x / 32) (x % 32) != 3)
    else
      let counts := Array.ofFn fun p : Fin 16 => packedSlots
        (packedAllowedMasks inSix mask opposite) p.val
      let count := fun p => counts[p]?.getD 0
      let total := chosenCount inSix mask + exteriorSlots count + 2
      (List.range 16).all fun p =>
        if inSix p then count p <= 1 else total <= 127 + count p

private def testBlock (start : Nat) : Bool := (List.range' start 27).all test

set_option maxRecDepth 4096
set_option maxHeartbeats 8000000 in
-- Validate one block of shell labels and their degree witnesses.
private theorem batch0 : testBlock 0 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
-- Validate one block of shell labels and their degree witnesses.
private theorem batch1 : testBlock 27 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
-- Validate one block of shell labels and their degree witnesses.
private theorem batch2 : testBlock 54 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
-- Validate one block of shell labels and their degree witnesses.
private theorem batch3 : testBlock 81 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
-- Validate one block of shell labels and their degree witnesses.
private theorem batch4 : testBlock 108 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
-- Validate one block of shell labels and their degree witnesses.
private theorem batch5 : testBlock 135 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
-- Validate one block of shell labels and their degree witnesses.
private theorem batch6 : testBlock 162 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
-- Validate one block of shell labels and their degree witnesses.
private theorem batch7 : testBlock 189 = true := by decide +kernel
set_option maxHeartbeats 8000000 in
-- Validate one block of shell labels and their degree witnesses.
private theorem batch8 : testBlock 216 = true := by decide +kernel

private theorem checked (label : Label) : test label.val = true := by
  have hn : label.val / 27 < 9 := by have h := label.isLt; omega
  have check (k : Nat) (hk : k < 9) : testBlock (27 * k) = true := by
    interval_cases k
    · exact batch0
    · exact batch1
    · exact batch2
    · exact batch3
    · exact batch4
    · exact batch5
    · exact batch6
    · exact batch7
    · exact batch8
  apply List.all_eq_true.mp (check (label.val / 27) hn)
  rw [List.mem_range'_1]
  omega

set_option maxHeartbeats 1200000 in
-- Transport the computed counts through the verified packed rows.
/-- Each occupied bank has at most one available point. For any exterior bank,
omitting its available count bounds the remaining joint capacity by 127. -/
theorem six_slots_le_127 (label : Label) (hne : label.val ≠ 0)
    (hdeg : ∀ (p : Fin 16) (u : Fin 32),
      chosenAtOn inSix label.val p.val u.val = true → chosenDegreeOn inSix label.val p.val u.val = 3) :
    (∀ p : Fin 16, inSix p.val = true → slots label.val p.val ≤ 1) ∧
      (∀ q : Fin 16, inSix q.val = false →
        (List.range 512).countP (fun x => chosenAtOn inSix label.val (x / 32) (x % 32)) +
          exteriorSlots (slots label.val) + 2 ≤ 127 + slots label.val q.val) := by
  let x := witness label.val
  have h := checked label
  by_cases hx : x < 512
  · have hbad : chosenAtOn inSix label.val (x / 32) (x % 32) = true ∧
        neighborCount (cachedOpposite (oppositeMasks inSix (chosenFreeMask label.val)))
          (x / 32) (x % 32) ≠ 3 := by
      simpa [test, hne, x, hx, chosenWithMask, chosenAtOn] using h
    let p : Fin 16 := ⟨x / 32, by omega⟩
    let u : Fin 32 := ⟨x % 32, by omega⟩
    rw [cachedDegree_eq inSix label.val _ _ p.isLt u.isLt] at hbad
    exact (hbad.2 (hdeg p u hbad.1)).elim
  let mask := chosenFreeMask label.val
  let masks := packedAllowedMasks inSix mask (oppositeMasks inSix mask)
  let counts := Array.ofFn fun p : Fin 16 => packedSlots masks p.val
  let count := fun p : Nat => counts[p]?.getD 0
  have hrow : ∀ p ∈ List.range 16, (if inSix p then count p <= 1
      else chosenCount inSix mask + exteriorSlots count + 2 <= 127 + count p) := by
    have ht : (List.range 16).all (fun p => if inSix p then count p <= 1
        else chosenCount inSix mask + exteriorSlots count + 2 <= 127 + count p) = true := by
      simpa only [test, hne, ite_false, show ¬ witness label.val < 512 from hx] using h
    intro p hp
    have hh := List.all_eq_true.mp ht p hp
    cases hb : inSix p
    · simp only [hb, Bool.false_eq_true, ite_false] at hh ⊢
      exact of_decide_eq_true hh
    · simp only [hb, ite_true] at hh ⊢
      exact of_decide_eq_true hh
  have heq (p : Nat) (hp : p < 16) : count p = slots label.val p := by
    simp only [count, counts, Array.getElem?_ofFn, hp, dite_true, Option.getD_some]
    exact packedSlots_eq label.val p hp
  have hsum : exteriorSlots count = exteriorSlots (slots label.val) := by
    unfold exteriorSlots
    apply congrArg List.sum
    apply List.map_congr_left
    intro p hp
    rw [heq p (List.mem_range.mp hp)]
  constructor
  · intro p hp
    have hh := hrow p.val (List.mem_range.mpr p.isLt)
    simpa [hp, heq _ p.isLt] using hh
  · intro q hq
    have hh := hrow q.val (List.mem_range.mpr q.isLt)
    change chosenCount inSix mask + exteriorSlots (slots label.val) + 2 ≤
      127 + slots label.val q.val
    simpa only [hq, Bool.false_eq_true, ite_false, hsum, heq _ q.isLt] using hh

#print axioms six_slots_le_127

end Q9SixShellCapacity
end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement
