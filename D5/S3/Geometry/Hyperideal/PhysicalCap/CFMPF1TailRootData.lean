/- GID: D5/S3/Geometry/Hyperideal/PhysicalCap/CFMPF1TailRootData
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/PhysicalCap/CFMPF1TailRootData
   mirror-E: none(waiver:literal-marked-flat-tail-certificate)
   anchors: []
   utility: none
   digest: Actual marked F1 slab root paths, full-owner fragments, and cut-root alignment certificate. -/
import D5.S3.Geometry.Hyperideal.CFMPConnectedMixedCapObstruction

namespace D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPF1TailRootData
set_option autoImplicit false
open CFMPMixedSplice (faceMove orbitRows asOwner pairs)

private def cells : List Nat := [0,1,2,5,6,10,19,29,39,80,81,82,83,94,100,106,110,114]
private def rootTable : Array Nat := #[
  0,1,2,3,4,5,0,7,8,9,10,11,0,13,14,15,
  16,17,18,19,20,21,22,5,24,25,26,3,28,29,30,31,
  32,3,34,35,36,37,38,3,40,41,42,43,44,3,46,47,
  48,7,50,3,52,53,0,1,2,15,16,59,0,7,8,3,
  4,53,0,13,14,9,10,71,72,19,2,21,4,5,42,31,
  80,3,46,35,24,43,86,3,28,47,36,25,92,3,40,29,
  30,1,98,3,34,5,48,37,104,3,52,41]
private def ownerTable : Array Nat := #[
  0,2,6,11,15,20,0,2,7,12,15,21,0,2,7,12,
  16,21,1,2,7,12,15,20,1,2,7,11,17,20,1,2,
  7,11,17,21,1,2,7,11,15,22,1,2,7,11,16,22,
  1,2,7,11,15,21,0,2,6,12,16,21,0,2,7,11,
  15,21,0,2,7,12,15,21,1,2,6,12,15,20,1,2,
  8,11,16,21,1,2,7,11,17,22,1,2,7,11,15,20,
  1,2,7,11,17,20,1,2,7,11,15,22]
private def parentTable : Array Nat := #[
  0,1,2,3,4,5,60,7,8,9,10,11,54,13,14,15,
  16,17,18,19,20,21,22,77,24,25,26,93,28,29,30,31,
  32,99,34,35,36,37,38,105,40,41,42,43,44,81,46,47,
  48,61,50,63,52,53,0,1,2,15,16,59,0,7,8,3,
  4,53,12,13,14,9,10,71,72,19,2,21,4,5,42,31,
  80,33,46,35,24,43,86,45,28,47,36,25,92,39,40,29,
  30,1,98,3,34,5,48,37,104,51,52,41]

def root (s : Nat) : Nat := rootTable[s]!
private def parent (s : Nat) : Nat := parentTable[s]!
private def cutCells : Bool → List Nat
  | false => [106,6]
  | true => [5,110]
def cutRoots : Bool → List Nat
  | false => [92,40,29,26,28]
  | true => [20,22,5,98,34]

/-- Actual connectivity of an omitted-pair occurrence under a marked
inner slab face. The two selected color-three cut faces are deleted. -/
private def neighbors (s : Nat) : List Nat :=
  let t := cells[s/6]!
  let (a,b) := pairs[s%6]!
  ([a,b] : List Nat).filterMap fun f =>
    let u := faceMove f t
    if cells.contains u && !(f == 3 && ((cutCells false ++ cutCells true).contains t))
    then some (6 * cells.findIdx (· == u) + s%6)
    else none

private def slot (t q : Nat) : Nat := 6*cells.findIdx (· == t)+q
def fullRoots : List Nat := [0,3,5,29]
private def actualFragment (r : Nat) : List Nat :=
  (List.range 18).filter fun i => (List.range 6).any fun q => root (6*i+q)==r
def fragment (r : Nat) : List Nat :=
  if r==0 then [0,1,2,9,10,11]
  else if r==3 then [0,4,5,6,7,8,10,13,14,15,16,17]
  else if r==5 then [0,3,12,16]
  else if r==29 then [4,15]
  else []
def wholeFragment (r : Nat) : Bool := r==0 || r==3

private def actualCutRoots (d : Bool) : List Nat :=
  ((cutCells d).flatMap fun t => ([2,4,5] : List Nat).map fun q => root (slot t q)).eraseDups
private def rootsAlign (d : Bool) : Bool :=
  (cutCells d).all fun t => ([2,4,5] : List Nat).all fun q =>
    let u := faceMove 3 t
    (cutCells (!d)).contains u &&
      (cutRoots d).findIdx (· == root (slot t q)) ==
        (cutRoots (!d)).findIdx (· == root (slot u q))

private def rowContains (o t : Nat) : Bool :=
  let (a,b,R) := orbitRows[o]!
  R.contains (asOwner a b t)
private def ownerMatches (s : Nat) : Bool :=
  let o := ownerTable[s]!
  let (a,b,R) := orbitRows[o]!
  let (c,d) := pairs[s%6]!
  o < 25 && a == c && b == d && R.contains (asOwner a b cells[s/6]!)
private def cellAudit : Bool :=
  ((List.range 160).filter (fun t => ([0,11,20] : List Nat).any (fun o => rowContains o t))) == cells
private def slotAudit (s : Nat) : Bool :=
  let r := root s
  ownerMatches s && root (6*(s/6)+(5-s%6)) != r &&
  r < 108 && r ≤ s && root r == r &&
  (fullRoots.contains r == ([0,11,20] : List Nat).contains ownerTable[s]!) &&
  (neighbors s).all (fun j => root j == r && ownerTable[j]! == ownerTable[s]!) &&
  (parent s == s || (neighbors s).contains (parent s)) &&
  (List.range 18).foldl (fun k _ => parent k) s == r
private def tileAudit (i : Nat) : Bool :=
  (List.range 6).all fun q => slotAudit (6*i+q)
private def fragmentAudit : Bool :=
  rootTable.size == 108 && ownerTable.size == 108 && parentTable.size == 108 &&
  (fullRoots.all fun r => root r == r && ([0,11,20] : List Nat).contains ownerTable[r]! &&
    fragment r == actualFragment r &&
    (wholeFragment r == ((fragment r).length == 2*(orbitRows[ownerTable[r]!]!).2.2.length)))
private def cutAudit : Bool :=
  ([false,true].all fun d =>
    actualCutRoots d == cutRoots d && (cutRoots d).map (fun r => ownerTable[r]!) == [7,15,20,7,17] &&
    rootsAlign d) &&
  (cutRoots false).all (fun r => !(cutRoots true).contains r)

/-- Actual root partition certificate: labels are constant across all
inner marked face incidences, and each occurrence has a marked parent
path to its own root. The two cut-root orders are aligned by the
actual face pairing, not by equality of projected owner numbers. -/
def rootAudit : Bool :=
  cellAudit && (List.range 18).all tileAudit && fragmentAudit && cutAudit


set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cellAudit_exact : cellAudit = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem tile0_exact : tileAudit 0 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem tile1_exact : tileAudit 1 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem tile2_exact : tileAudit 2 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem tile3_exact : tileAudit 3 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem tile4_exact : tileAudit 4 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem tile5_exact : tileAudit 5 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem tile6_exact : tileAudit 6 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem tile7_exact : tileAudit 7 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem tile8_exact : tileAudit 8 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem tile9_exact : tileAudit 9 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem tile10_exact : tileAudit 10 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem tile11_exact : tileAudit 11 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem tile12_exact : tileAudit 12 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem tile13_exact : tileAudit 13 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem tile14_exact : tileAudit 14 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem tile15_exact : tileAudit 15 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem tile16_exact : tileAudit 16 = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem tile17_exact : tileAudit 17 = true := by decide +kernel
set_option maxRecDepth 8192 in
private theorem allTiles_exact : (List.range 18).all tileAudit = true := by
  rw [show List.range 18 = [0,1,2,3,4,5,6,7,8,9,10,11,12,13,14,15,16,17] from by decide]
  simp only [List.all_cons,List.all_nil,tile0_exact, tile1_exact, tile2_exact, tile3_exact, tile4_exact, tile5_exact, tile6_exact, tile7_exact, tile8_exact, tile9_exact, tile10_exact, tile11_exact, tile12_exact, tile13_exact, tile14_exact, tile15_exact, tile16_exact, tile17_exact] <;> rfl
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem fragmentAudit_exact : fragmentAudit = true := by decide +kernel
set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
private theorem cutAudit_exact : cutAudit = true := by decide +kernel

theorem actual_f1_cut_root_certificate : rootAudit = true := by
  rw [rootAudit,cellAudit_exact,allTiles_exact,fragmentAudit_exact,cutAudit_exact] <;> rfl

#print axioms actual_f1_cut_root_certificate
end D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPF1TailRootData
