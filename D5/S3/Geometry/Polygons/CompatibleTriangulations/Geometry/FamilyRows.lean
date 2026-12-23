/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/Geometry/FamilyRows
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Geometry/Polygons/CompatibleTriangulations/ThroughEight.compatible_through_eight; instance=D5/S3/Geometry/Polygons/CompatibleTriangulations/Certificates/Meshes/Family8All.allRows8_check
   digest: Family rows for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.Geometry.FamilyCertificate
import D5.S3.Geometry.Polygons.CompatibleTriangulations.SignPatterns.FastSignIndex

namespace CompatibleTriangulations

open Set FiniteMeshChecks

namespace PackedSignSearch

def readLabel {n : Nat} [NeZero n] (packed : Nat) (shift : Nat) : Fin n :=
  Fin.ofNat _ (packed / 8^shift % 8)

def readQuad {n : Nat} [NeZero n] (packed shift : Nat) : Fin n × Fin n × Fin n × Fin n :=
  (readLabel packed shift, readLabel packed (shift+1),
   readLabel packed (shift+2), readLabel packed (shift+3))

def readSeed {n : Nat} [NeZero n] (hull packed : Nat) : List (SeedMove (Fin n)) :=
  let hullSize := hull % 16
  let hullData := hull / 16
  let earMoves := (List.range (hullSize-3)).map fun i =>
    SeedMove.ear (readLabel hullData 0) (readLabel hullData (i+2))
      (readLabel hullData (i+3))
  let innerSize := packed % 8
  let innerData := packed / 8
  let innerMoves := (List.range innerSize).map fun i =>
    let (a,b,c,d) := readQuad innerData (4*i)
    SeedMove.split a b c d
  earMoves ++ innerMoves

def readWitness (n hull packed : Nat) : FamilyWitness (n+1) :=
  let hullData := hull / 16
  let innerSize := packed % 8
  let flipData := packed / 8 / 8^(4*innerSize)
  let flipSize := flipData % 8
  let transitions := (List.range flipSize).map fun i => readQuad (flipData / 8) (4*i)
  let relabelData := flipData / 8 / 8^(4*flipSize)
  ⟨readLabel hullData 0, readLabel hullData 1, readLabel hullData 2,
   readSeed hull packed, transitions, fun i => readLabel relabelData i.val⟩

def unpackFaces (n code : Nat) : Faces (Fin n) :=
  ((signKeys n).filter (fun (a,b,c) => code.testBit (bitIndex a b c))).toFinset.image
      (fun (a,b,c) => {a,b,c})

structure FamilyRow where
  signs : Nat
  hull : Nat
  items : List (Nat × Nat)

def FamilyRow.checkItem (n : Nat) (row : FamilyRow) (item : Nat × Nat) : Bool :=
  (readWitness n row.hull item.2).check (orderedSign row.signs) (unpackFaces (n+1) item.1)

/-- Use the closed-form index when it agrees with the census order. -/
private def certificateSigns {n : Nat} (mask : Nat) (a b c : Fin n) : Bool :=
  if 3 ≤ n ∧ n ≤ 8 ∧ a ≠ b ∧ b ≠ c ∧ c ≠ a then signsAt mask a b c
  else orderedSign mask a b c

private theorem certificate_signs_eq {n : Nat} (mask : Nat) :
    (certificateSigns (n := n) mask) = orderedSign mask := by
  funext a b c
  unfold certificateSigns
  split
  · rename_i checks
    obtain ⟨lower,upper,ab,bc,ca⟩ := checks
    exact signsAt_eq (fastIndex_eq lower upper) mask a b c ab bc ca
  · rfl

private def certificateFaces (n code : Nat) : Faces (Fin n) :=
  ((signKeys n).filter (fun (a,b,c) => code.testBit (fastIndex a b c))).toFinset.image
    (fun (a,b,c) => {a,b,c})

private theorem keys_increasing {n : Nat} {a b c : Fin n}
    (h : (a,b,c) ∈ signKeys n) : a < b ∧ b < c := by
  unfold signKeys at h
  obtain ⟨z,_,zPart⟩ := List.mem_flatMap.mp h
  obtain ⟨x,_,xPart⟩ := List.mem_flatMap.mp zPart
  obtain ⟨y,yPart,equal⟩ := List.mem_map.mp xPart
  cases equal
  exact (by simpa only [List.mem_filter, Bool.and_eq_true, decide_eq_true_eq] using yPart :
    b ∈ List.ofFn (fun v : Fin n => v) ∧ a < b ∧ b < c).2

private theorem certificate_faces_eq {n : Nat} (lower : 3 ≤ n) (upper : n ≤ 8) (code : Nat) :
    certificateFaces n code = unpackFaces n code := by
  unfold certificateFaces unpackFaces
  congr 2
  apply List.filter_congr
  rintro ⟨a,b,c⟩ present
  obtain ⟨ab,bc⟩ := keys_increasing present
  change code.testBit (fastIndex a b c) = code.testBit (bitIndex a b c)
  rw [fastIndex_eq lower upper _ _ _ ab bc]

private def FamilyRow.checkByCensus (n : Nat) (row : FamilyRow) : Bool :=
  let signs := orderedSign (n:=n+1) row.signs
  ((boundaryLabels signs).card == row.hull % 16) &&
    row.items.all (row.checkItem n)

def FamilyRow.check (n : Nat) (row : FamilyRow) : Bool :=
  if 3 ≤ n+1 ∧ n+1 ≤ 8 then
    let signs := certificateSigns (n := n+1) row.signs
    ((boundaryLabels signs).card == row.hull % 16) &&
      row.items.all (fun (code,packed) =>
        (readWitness n row.hull packed).check signs (certificateFaces (n+1) code))
  else row.checkByCensus n

private theorem FamilyRow.check_eq_census (n : Nat) (r : FamilyRow) :
    r.check n = r.checkByCensus n := by
  unfold FamilyRow.check
  split
  · rename_i bounds
    simp only [FamilyRow.checkByCensus, certificate_signs_eq]
    apply congrArg (fun checked => ((boundaryLabels (orderedSign (n:=n+1) r.signs)).card == r.hull % 16) && checked)
    refine List.all_congr rfl ?_
    rintro ⟨code,packed⟩
    change (readWitness n r.hull packed).check (orderedSign r.signs) (certificateFaces (n+1) code) =
      (readWitness n r.hull packed).check (orderedSign r.signs) (unpackFaces (n+1) code)
    rw [certificate_faces_eq bounds.1 bounds.2]
  · rfl

theorem FamilyRow.check_sound {n : Nat} {p : Fin (n+1) → CTPoint}
    (hp : ctGeneral p) (row : FamilyRow) (hMatch : Matches p (orderedSign row.signs))
    (hCheck : row.check n = true) {code : Nat}
    (hCode : ∃ w, (code,w) ∈ row.items) :
    ∃ e : Equiv.Perm (Fin (n+1)),
      ctMesh (p ∘ e) (convexHull ℝ (range p)) (labels (unpackFaces (n+1) code)) := by
  obtain ⟨w,hw⟩ := hCode
  rw [row.check_eq_census] at hCheck
  change (((boundaryLabels (orderedSign (n:=n+1) row.signs)).card == row.hull % 16) &&
    row.items.all (row.checkItem n)) = true at hCheck
  have hAll := (Bool.and_eq_true_iff.mp hCheck).2
  have hItem := List.all_eq_true.mp hAll (code,w) hw
  exact FamilyWitness.sound hp hMatch (readWitness n row.hull w)
    (unpackFaces (n+1) code) hItem

theorem FamilyRow.check_hull {n : Nat} [Nontrivial (Fin (n+1))]
    {p : Fin (n+1) → CTPoint} (hp : ctGeneral p) (row : FamilyRow)
    (hMatch : Matches p (orderedSign row.signs)) (hCheck : row.check n = true) :
    (ctBoundary p).ncard = row.hull % 16 := by
  rw [row.check_eq_census] at hCheck
  rw [← boundaryLabels_card hp hMatch]
  exact beq_iff_eq.mp (Bool.and_eq_true_iff.mp hCheck).1

end PackedSignSearch

end CompatibleTriangulations
