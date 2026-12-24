/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/ExplicitOrbitData
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Geometry/Polygons/CompatibleTriangulations/ThroughEight.compatible_through_eight; instance=D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Orbits/Orbit7All.allOrbitEntries7_accepted
   digest: Explicit orbit data for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.SignPatterns.PivotPartitions

namespace CompatibleTriangulations

open FiniteMeshChecks

namespace PackedSignSearch

def readTransform (n packed : Nat) : Transform (n+1) :=
  ⟨fun i => readLabel (packed / 2) i.val, packed % 2 == 1⟩

abbrev OrbitWitness := Nat × Nat

def checkOrbitWitness (n : Nat) (rows : Array FamilyRow) (mask : Nat)
    (w : OrbitWitness) : Bool :=
  match rows[w.1]? with
  | none => false
  | some row =>
    let t := readTransform n w.2
    packTransformed mask t == row.signs && decide (Function.Injective t.labels)

def checkOrbitList (n : Nat) (rows : Array FamilyRow) :
    List Nat → List OrbitWitness → Bool
  | [], [] => true
  | mask :: tail, w :: rest => checkOrbitWitness n rows mask w && checkOrbitList n rows tail rest
  | _, _ => false

theorem checkOrbitList_sound {n : Nat} (lo : 3 ≤ n+1) (hi : n+1 ≤ 8)
    (rows : Array FamilyRow) (masks : List Nat) (witnesses : List OrbitWitness)
    (checked : checkOrbitList n rows masks witnesses = true) :
    ∀ mask ∈ masks, ∃ row ∈ rows, ∃ t : Transform (n+1),
      matchesTransform mask row.signs t = true := by
  induction masks generalizing witnesses with
  | nil => simp
  | cons first tail ih =>
    intro mask hmem
    cases witnesses with
    | nil => simp [checkOrbitList] at checked
    | cons head rest =>
      obtain ⟨hHead,hTail⟩ := Bool.and_eq_true_iff.mp checked
      rcases List.mem_cons.mp hmem with he | hmem
      · subst mask
        unfold checkOrbitWitness at hHead
        cases hRow : rows[head.1]? with
        | none => simp [hRow] at hHead
        | some row =>
          rw [hRow] at hHead
          obtain ⟨hs,hinj⟩ := Bool.and_eq_true_iff.mp hHead
          exact ⟨row, Array.mem_iff_getElem.mpr ⟨head.1,Array.getElem?_eq_some_iff.mp hRow⟩,
            readTransform n head.2,
            checked_packedTransform lo hi _ _ _ (of_decide_eq_true hinj) (beq_iff_eq.mp hs)⟩
      · exact ih rest hTail mask hmem

theorem geometry_of_orbit_lists {n depth : Nat} (lo : 3 ≤ n+1) (hi : n+1 ≤ 8)
    (rows : List FamilyRow)
    (verified : ∀ mask ∈ pivotHeads (n+1) depth, ∃ ws,
      checkOrbitList n rows.toArray (pivotTail (n+1) depth mask) ws = true)
    {p : Fin (n+1) → CTPoint} (hp : ctGeneral p) (hx : StrictMono (fun i => (p i).1)) :
    ∃ row ∈ rows, ∃ (f : Equiv.Perm (Fin (n+1))) (mirror : Bool),
      Matches (orientMesh (p ∘ f) mirror) (orderedSign row.signs) := by
  obtain ⟨e,mask,hMask,hBits⟩ := pivotCensus_covers_coordinates hp hx
  rw [pivotCensus_partition (n+1) depth] at hMask
  obtain ⟨headMask,hHead,hTail⟩ := List.mem_flatMap.mp hMask
  obtain ⟨ws,hChecked⟩ := verified headMask hHead
  obtain ⟨row,hr,t,ht⟩ := checkOrbitList_sound lo hi _ _ ws hChecked mask hTail
  have good := ctGeneral_relabel hp e
  obtain ⟨f,hf⟩ := matchesTransform_sound lo hi good (orderedSign_matches good hBits) t ht
  have he : (p ∘ e) ∘ f = p ∘ (f.trans e) := by funext i; rfl
  exact ⟨row, by simpa using hr, f.trans e, t.reflection, by rwa [he] at hf⟩

end PackedSignSearch

end CompatibleTriangulations
