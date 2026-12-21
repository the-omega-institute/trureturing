/- GID: D5/S3/Combinatorics/Graph/MutualVisibility/CompleteMobileFivePoint/OrientationTables
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:formal-unit-only)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/Graph/MutualVisibility/CompleteMobileFivePoint/OrbitCoverage.classifyTable; instance=D5/S3/Combinatorics/Graph/MutualVisibility/CompleteMobileFivePoint/OrientationTables.decode_encode
   digest: Orientation table encoding and necessary five-point sign conditions. -/

import D5.S3.Combinatorics.Graph.MutualVisibility.SegmentDisjointnessComparison.VisibilityGeometry
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.FinCases

namespace VisibilityGeometry.FiveOrderTypes

abbrev Slot := Fin 10
abbrev Table := Slot → Bool
abbrev Code := Fin 1024
abbrev Representative := Fin 3
abbrev Triple := PointIndex × PointIndex × PointIndex

def triples : Slot → Triple :=
  ![(0,1,2), (0,1,3), (0,1,4), (0,2,3), (0,2,4), (0,3,4),
    (1,2,3), (1,2,4), (1,3,4), (2,3,4)]

def flip (reverse sign : Bool) : Bool := if reverse then !sign else sign

def lookup (i j k : PointIndex) : Option (Slot × Bool) :=
  (List.finRange 10).findSome? fun t =>
    let (a,b,c) := triples t
    if (i,j,k) = (a,b,c) ∨ (i,j,k) = (b,c,a) ∨ (i,j,k) = (c,a,b) then
      some (t, false)
    else if (i,j,k) = (b,a,c) ∨ (i,j,k) = (a,c,b) ∨ (i,j,k) = (c,b,a) then
      some (t, true)
    else none

def chi (table : Table) (i j k : PointIndex) : Bool :=
  match lookup i j k with
  | some (t, reverse) => flip reverse (table t)
  | none => false

def lookupSpec (i j k : PointIndex) (t : Slot) (reverse : Bool) : Prop :=
  let (a,b,c) := triples t
  if reverse then
    (i,j,k) = (b,a,c) ∨ (i,j,k) = (a,c,b) ∨ (i,j,k) = (c,b,a)
  else
    (i,j,k) = (a,b,c) ∨ (i,j,k) = (b,c,a) ∨ (i,j,k) = (c,a,b)

instance (i j k : PointIndex) (t : Slot) (reverse : Bool) :
    Decidable (lookupSpec i j k t reverse) := by unfold lookupSpec; split; infer_instance

theorem lookup_sound :
    ∀ i j k t reverse, lookup i j k = some (t, reverse) → lookupSpec i j k t reverse := by
  decide +kernel

theorem lookup_total :
    ∀ i j k : PointIndex, i ≠ j → i ≠ k → j ≠ k → lookup i j k ≠ none := by
  decide +kernel

theorem triples_distinct : ∀ t : Slot,
    (triples t).1 ≠ (triples t).2.1 ∧ (triples t).1 ≠ (triples t).2.2 ∧
      (triples t).2.1 ≠ (triples t).2.2 := by decide +kernel

-- Row s is the increasing complement of s.
def complement : PointIndex → PointIndex × PointIndex × PointIndex × PointIndex :=
  ![(1,2,3,4), (0,2,3,4), (0,1,3,4), (0,1,2,4), (0,1,2,3)]

def mulSign (a b : Bool) : Bool := if a then b else !b

def affineCondition (table : Table) (s : PointIndex) : Prop :=
  let (a,b,c,d) := complement s
  let x := chi table b c d
  x ≠ !chi table a c d ∨ x ≠ chi table a b d ∨ x ≠ !chi table a b c

def pluckerCondition (table : Table) (s : PointIndex) : Prop :=
  let (a,b,c,d) := complement s
  let x := mulSign (chi table s a b) (chi table s c d)
  x ≠ !(mulSign (chi table s a c) (chi table s b d)) ∨
    x ≠ mulSign (chi table s a d) (chi table s b c)

instance (table : Table) (s : PointIndex) : Decidable (affineCondition table s) := by
  unfold affineCondition; infer_instance

instance (table : Table) (s : PointIndex) : Decidable (pluckerCondition table s) := by
  unfold pluckerCondition; infer_instance

def Necessary (table : Table) : Prop :=
  ∀ s : PointIndex, affineCondition table s ∧ pluckerCondition table s

instance (table : Table) : Decidable (Necessary table) := by unfold Necessary; infer_instance

def decode (n : Code) : Table := fun i => n.val.testBit i.val

-- The nesting fixes the vector constructor order and keeps the reflection check finite.
def packBit (bit : Bool) (tail : Nat) : Nat := (if bit then 1 else 0) + 2 * tail

def encode (t : Table) : Code :=
  Fin.ofNat 1024 (packBit (t 0) (packBit (t 1) (packBit (t 2) (packBit (t 3)
    (packBit (t 4) (packBit (t 5) (packBit (t 6) (packBit (t 7)
    (packBit (t 8) (packBit (t 9) 0))))))))))

set_option maxRecDepth 10000 in
set_option maxHeartbeats 0 in
private theorem decode_encode_vec :
    ∀ a b c d e f g h i j : Bool,
      ∀ k : Slot, decode (encode ![a,b,c,d,e,f,g,h,i,j]) k = (![a,b,c,d,e,f,g,h,i,j] : Table) k := by
  decide +kernel

theorem decode_encode (t : Table) : decode (encode t) = t := by
  have h : (![t 0,t 1,t 2,t 3,t 4,t 5,t 6,t 7,t 8,t 9] : Table) = t := by
    funext k
    fin_cases k <;> rfl
  rw [← h]
  exact funext (decode_encode_vec _ _ _ _ _ _ _ _ _ _)

def pointsCQ : PointIndex → QPoint := ![(0,0), (4,0), (4,4), (0,4), (1,2)]

def repQ : Representative → PointIndex → QPoint := ![pointsAQ, pointsBQ, pointsCQ]

def repPoint (r : Representative) (i : PointIndex) : RPoint := toReal (repQ r i)

def repTable (r : Representative) (t : Slot) : Bool :=
  let (a,b,c) := triples t
  decide (0 < orientation (repQ r a) (repQ r b) (repQ r c))

def acted (r : Representative) (p : PointIndex → PointIndex) (reverse : Bool) (t : Slot) : Bool :=
  let (a,b,c) := triples t
  flip reverse (chi (repTable r) (p a) (p b) (p c))

end VisibilityGeometry.FiveOrderTypes
