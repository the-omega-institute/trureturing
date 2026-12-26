/- GID: D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPF1TailClosureData
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/PhysicalCap/CFMPF1TailClosureData
   mirror-E: none(waiver:literal-marked-flat-tail-certificate)
   anchors: []
   utility: none
   digest: Packed actual compulsory-flat closure enumeration and exact minimal seed tables. -/
import D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPF1TailRootData

namespace D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPF1TailClosureData
set_option autoImplicit false
open D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPF1TailRootData (root fullRoots fragment wholeFragment cutRoots)

private def cap (r : Nat) : Nat := if fullRoots.contains r then 2 else 1
/-- Two bits per actual occurrence root; every accepted root count is
at most two, so additions cannot carry into another root field. -/
private def readRootCount (C r : Nat) : Nat := (C / 4^r) % 4
private def forcedNow (C : Nat) (F : List Nat) : List Nat :=
  (F ++ fullRoots.filter (fun r => readRootCount C r == 2)).eraseDups
private def missing (W : Nat) (F : List Nat) : List Nat :=
  (List.range 18).filter fun i => ((W / 2^i) % 2 == 0) && F.any (fun r => (fragment r).contains i)
private def terminalOK (C : Nat) (F : List Nat) : Bool :=
  F.all fun r => !(wholeFragment r) || readRootCount C r == 2

/-- A closure enumerates the actual known-wide counts from the forced
fragments. Each added cell chooses a wide opposite pair (indices q,5-q);
only newly double-wide allowed roots force their entire fragment.
Fuel 18 is the actual number of distinct slab cells. The two-bit count
word and one-bit known-cell word carry no cross-field additions. -/
private def closeKnown : Nat → Nat → Nat → List Nat → List Nat →
    List (Nat × List Nat)
  | 0,W,C,F,_ =>
    let F := forcedNow C F
    if (missing W F).isEmpty && terminalOK C F then [(C,F)] else []
  | fuel+1,W,C,F,Q =>
    let F := forcedNow C F
    match (missing W F).head? with
    | none => if terminalOK C F then [(C,F)] else []
    | some i =>
      (if Q.isEmpty then [0,1,2] else Q.take 1).flatMap fun q =>
        let a := root (6*i+q)
        let b := root (6*i+5-q)
        if readRootCount C a+1 ≤ cap a && readRootCount C b+1 ≤ cap b then
          closeKnown fuel (W+2^i) (C+4^a+4^b) F Q.tail
        else []

private def cutRoot (d : Bool) : Nat := (cutRoots d)[2]!
private def readCounts (d : Bool) (C : Nat) : Nat :=
  let R := cutRoots d
  readRootCount C R[0]! + 2*readRootCount C R[1]! + 4*readRootCount C R[2]! +
    12*readRootCount C R[3]! + 24*readRootCount C R[4]!

private def encodeVariant (d : Bool) (C : Nat) (F : List Nat) : Nat :=
  49*readCounts (!d) C + (if F.contains (cutRoot d) then readCounts d C else 48)
private def directCodes (d : Bool) : List Nat :=
  ((closeKnown 18 0 0 [cutRoot (!d)] []).map fun (C,F) => encodeVariant d C F).eraseDups

/-- All 27 first-three-choice branches of the same mandatory
two-cut seed. A branch terminating before the third choice is allowed
to repeat; the final list erases duplicates. -/
def bothPart (k : Nat) : List Nat :=
  ((closeKnown 18 0 0 [cutRoot true,cutRoot false]
      [k/9,(k/3)%3,k%3]).map fun (C,F) => encodeVariant false C F).eraseDups
def firstBand : List Nat :=
  (bothPart 0 ++
    bothPart 1 ++
    bothPart 2 ++
    bothPart 3 ++
    bothPart 4 ++
    bothPart 5 ++
    bothPart 6 ++
    bothPart 7 ++
    bothPart 8)

def secondBand : List Nat :=
  (bothPart 9 ++
    bothPart 10 ++
    bothPart 11 ++
    bothPart 12 ++
    bothPart 13 ++
    bothPart 14 ++
    bothPart 15 ++
    bothPart 16 ++
    bothPart 17)

def thirdBand : List Nat :=
  (bothPart 18 ++
    bothPart 19 ++
    bothPart 20 ++
    bothPart 21 ++
    bothPart 22 ++
    bothPart 23 ++
    bothPart 24 ++
    bothPart 25 ++
    bothPart 26)
def bothCodes : List Nat := (firstBand ++ secondBand ++ thirdBand).eraseDups
def swapCode (z : Nat) : Nat := 49*(z%49)+z/49

/-- The actual finite graph codes use mixed radix (2,2,3,2,2) on the
five ordered cut roots. A variant code is 49*incoming+outgoing;
outgoing 48 means the closure stops. The optional incoming-plus-outgoing
seed is independent of direction; swap the recorded cut count codes to
reverse its orientation. In this case both cut roots remain forced. -/
def actualTailCodes : Bool → Bool → List Nat
  | false,false => directCodes false
  | true,false => directCodes true
  | false,true => bothCodes
  | true,true => (bothCodes.map swapCode).eraseDups

def negativeMinimal : List Nat := [
  1616,1028,1714,1126,538,1518,930,1665,1077,489,1469,881,440,832,342,734,
  1014,2204,1420,818,2008,916,2106,867,2057,293,1273,671,1861]
def positiveMinimal : List Nat := [
  440,342,293,1420,1273,832,734,1861,671,769,768,783]

set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem negativeMinimal_exact : actualTailCodes false false = negativeMinimal := by decide +kernel
set_option maxRecDepth 16384 in
set_option maxHeartbeats 0 in
private theorem positiveMinimal_exact : actualTailCodes true false = positiveMinimal := by decide +kernel

theorem actual_minimal_seed_tables :
    actualTailCodes false false = negativeMinimal ∧
    actualTailCodes true false = positiveMinimal :=
  ⟨negativeMinimal_exact,positiveMinimal_exact⟩

#print axioms actual_minimal_seed_tables
end D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPF1TailClosureData
