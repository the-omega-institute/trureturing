/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/PackedSearch
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Packed search for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.SignPatterns.CensusSearch

namespace CompatibleTriangulations

namespace PackedSignSearch

/-- Each condition checks one increasing quadruple in the packed table. -/
abbrev Constraint := Nat × Nat × Nat × Nat

def validAt (mask : Nat) (q : Constraint) : Bool :=
  oneSignChange (mask.testBit q.1) (mask.testBit q.2.1)
    (mask.testBit q.2.2.1) (mask.testBit q.2.2.2)

def extendBit (mask index : Nat) (bit : Bool) : Nat :=
  if bit then mask ||| 2^index else mask

theorem extendBit_other {mask i j : Nat} (h : i ≠ j) (bit : Bool) :
    (extendBit mask i bit).testBit j = mask.testBit j := by
  cases bit <;> simp [extendBit, Nat.testBit_or, Nat.testBit_two_pow_of_ne h]

theorem extendBit_at {mask i : Nat} (h : mask.testBit i = false) (bit : Bool) :
    (extendBit mask i bit).testBit i = bit := by
  cases bit <;> simp [extendBit, Nat.testBit_or,h]

/-- Schedule a condition when its last bit becomes available. -/
def completeAt (j : Nat) (q : Constraint) : Bool :=
  max q.1 (max q.2.1 (max q.2.2.1 q.2.2.2)) == j

end PackedSignSearch

end CompatibleTriangulations
