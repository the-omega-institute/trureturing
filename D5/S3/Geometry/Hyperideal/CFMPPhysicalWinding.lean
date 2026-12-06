/- GID: D5/S3/Geometry/Hyperideal/CFMPPhysicalWinding
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/CFMPPhysicalWinding
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Geometry/Hyperideal/CFMPPhysicalWinding.literal_physical_prefix_angles; instance=D5/S3/Geometry/Hyperideal/CFMPPhysicalWinding.literalPhysicalPasses; result=D5/S3/Geometry/Hyperideal/CFMPPhysicalWinding.literal_physical_prefix_angles
   digest: Exact strict full-turn lower bound with true face-row words of the original 160-tet carrier. -/

import D5.S3.Geometry.Hyperideal.CFMPRationalAngleWinding

namespace CFMPPhysicalWind
noncomputable section
open Real CFMPMixedSplice CFMPAngleWind

def physicalDirections : List (List Nat × ℤ) := [([29,29,29,29,29],3271), ([29,29,29,29,34],3136), ([29,29,29,29,60],2592), ([29,29,29,34,29],3136), ([29,29,29,60,29],2592), ([29,29,29,60,34],2570), ([29,29,29,60,60],2409), ([29,29,34,29,29],3136), ([29,29,60,29,29],2592), ([29,29,60,29,34],2509), ([29,29,60,29,60],2156), ([29,60,29,29,29],2592), ([29,60,29,29,60],1016), ([29,60,29,60,29],2156), ([29,60,29,60,60],1016), ([29,60,60,29,29],2409), ([29,60,60,29,60],1016), ([34,29,29,29,29],4080), ([34,29,29,60,29],3242), ([60,29,29,29,29],6896), ([60,29,29,29,60],5529), ([60,29,29,60,29],5529), ([60,29,29,34,29],6616), ([60,29,60,29,29],5529), ([60,60,29,29,29],5529), ([60,60,29,29,60],3535)]

/-- A true face-row grouping uses the lengths in opposite faces through the
target edge. The frozen tuple groups by physical endpoint instead. -/
def trueFaceOrder : List Nat → List Nat
  | [x,a,b,d,e] => [x,a,d,b,e]
  | xs => xs

theorem physical_winding_corner_checks :
    physicalDirections.length = 26 ∧ physicalDirections.all validateRational = true := by decide

def physicalLookup (w : List Nat) : ℤ :=
   ((physicalDirections.find? fun a => a.1 == w).map Prod.snd).getD 0

def physicalOwnerWord (a b : Nat) (row : List Nat) : List ℤ :=
   ((row.flatMap fun t => [t,faceMove b t]).take 12).map
      fun t => physicalLookup (trueFaceOrder (capWord 3 a b t))

set_option maxHeartbeats 12000000 in
set_option maxRecDepth 50000 in
theorem literalPhysicalPasses :
    orbitRows.length = 25 ∧
    (orbitRows.all fun (a,b,row) => ownerPasses (physicalOwnerWord a b row)) = true := by decide

/-- All the original owner rows pass a strict full turn in the actual face order.
This certificate is the finite winding supplier; geometric full-box transfer
and the co-volume gluing are not asserted by this declaration. -/
theorem literal_physical_prefix_angles (a b : Nat) (row : List Nat)
    (hm : (a,b,row) ∈ orbitRows) :
    2 * π < ((physicalOwnerWord a b row).map (angle 10000)).sum := by
  apply verified_word_above
  exact (List.all_eq_true.mp literalPhysicalPasses.2) (a,b,row) hm

#print axioms physical_winding_corner_checks
#print axioms literalPhysicalPasses
#print axioms literal_physical_prefix_angles
end
end CFMPPhysicalWind
