/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/OrbitSignData
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Geometry/Polygons/CompatibleTriangulations/ThroughEight.compatible_through_eight; instance=D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Orbits/Orbit7All.allOrbitEntries7_accepted
   digest: Orbit sign data for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.SignPatterns.ExplicitOrbitData

namespace CompatibleTriangulations

namespace PackedSignSearch

def checkSignWitness (n : Nat) (signatures : Array Nat) (mask : Nat) (w : OrbitWitness) : Bool :=
  match signatures[w.1]? with
  | none => false
  | some signature =>
    let t := readTransform n w.2
    packTransformed mask t == signature && decide (Function.Injective t.labels)

def checkSignList (n : Nat) (signatures : Array Nat) :
    List Nat → List OrbitWitness → Bool
  | [], [] => true
  | mask :: tail, w :: rest =>
      checkSignWitness n signatures mask w && checkSignList n signatures tail rest
  | _, _ => false

theorem checkSignList_eq (n : Nat) (rows : Array FamilyRow) (masks : List Nat)
    (items : List OrbitWitness) :
    checkSignList n (rows.map FamilyRow.signs) masks items = checkOrbitList n rows masks items := by
  induction masks generalizing items with
  | nil => cases items <;> rfl
  | cons mask tail ih =>
    cases items with
    | nil => rfl
    | cons item rest =>
      simp only [checkSignList,checkOrbitList,ih,checkSignWitness,checkOrbitWitness,Array.getElem?_map]
      cases rows[item.1]? <;> rfl

theorem checkSignList_consumed (n : Nat) (rows : List FamilyRow) (signatures : List Nat)
    (hSigns : rows.map FamilyRow.signs = signatures) (masks : List Nat) (items : List OrbitWitness)
    (h : checkSignList n signatures.toArray masks items = true) :
    checkOrbitList n rows.toArray masks items = true := by
  rw [← hSigns] at h
  have equality : (rows.map FamilyRow.signs).toArray = rows.toArray.map FamilyRow.signs := by simp
  rw [equality,checkSignList_eq] at h
  exact h

end PackedSignSearch

end CompatibleTriangulations
