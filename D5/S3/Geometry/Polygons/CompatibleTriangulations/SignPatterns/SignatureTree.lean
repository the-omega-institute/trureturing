/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/SignatureTree
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/GeometryFromTree.geometry_of_tree_orbits; instance=D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Orbits/TreeOrbitAll8.treeOrbitEntries8_accepted
   digest: Signature tree for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.SignPatterns.PackedPivotTail

namespace CompatibleTriangulations

open FiniteMeshChecks

namespace PackedSignSearch

inductive SignatureTree where
  | leaf (values : List Nat)
  | branch (splitIndex : Nat) (left right : SignatureTree)

def SignatureTree.signatures : SignatureTree → List Nat
  | .leaf values => values
  | .branch _ left right => left.signatures ++ right.signatures

def SignatureTree.lookup : SignatureTree → Nat → Option Nat
  | .leaf values, i => values[i]?
  | .branch splitIndex left right, i =>
    if i < splitIndex then left.lookup i else right.lookup (i - splitIndex)

theorem SignatureTree.lookup_mem {t : SignatureTree} {i value : Nat}
    (h : t.lookup i = some value) : value ∈ t.signatures := by
  induction t generalizing i with
  | leaf values =>
    exact List.mem_iff_getElem.mpr ⟨i,List.getElem?_eq_some_iff.mp h⟩
  | branch splitIndex left right ihLeft ihRight =>
    change (if i < splitIndex then left.lookup i else right.lookup (i - splitIndex)) =
      some value at h
    split at h
    · exact List.mem_append_left _ (ihLeft h)
    · exact List.mem_append_right _ (ihRight h)

def checkTreeList (signatures : SignatureTree) : List Nat → List OrbitWitness → Bool
  | [], [] => true
  | mask :: tail, w :: rest =>
    (match signatures.lookup w.1 with
      | none => false
      | some code =>
        let t := readTransform 7 w.2
        packTransformed mask t == code && decide (Function.Injective t.labels)) &&
      checkTreeList signatures tail rest
  | _, _ => false

theorem checkTreeList_sound (tree : SignatureTree) (masks : List Nat)
    (ws : List OrbitWitness) (h : checkTreeList tree masks ws = true) :
    ∀ m ∈ masks, ∃ code ∈ tree.signatures, ∃ t : Transform 8,
      matchesTransform m code t = true := by
  induction masks generalizing ws with
  | nil => simp
  | cons current remaining ih =>
    intro m hm
    cases ws with
    | nil => simp [checkTreeList] at h
    | cons w next =>
      obtain ⟨first,rest⟩ := Bool.and_eq_true_iff.mp h
      rcases List.mem_cons.mp hm with e | hm
      · subst m
        cases he : tree.lookup w.1 with
        | none => simp [he] at first
        | some code =>
          rw [he] at first
          obtain ⟨hCode,hInj⟩ := Bool.and_eq_true_iff.mp first
          exact ⟨code,tree.lookup_mem he,readTransform 7 w.2,
            checked_packedTransform (by decide) (by decide) _ _ _
              (of_decide_eq_true hInj) (beq_iff_eq.mp hCode)⟩
      · exact ih next rest m hm

end PackedSignSearch

end CompatibleTriangulations
