/- GID: D5/S3/Geometry/Polygons/CompatibleTriangulations/SignPatterns/OrbitCandidates
   generality: G
   mirror-B: none(waiver:covered-by-compatible-triangulations-blueprint)
   mirror-E: none(waiver:real-affine-geometry)
   anchors: []
   utility: none
   digest: Orbit candidates for compatible planar triangulations. -/

import D5.S3.Geometry.Polygons.CompatibleTriangulations.SignPatterns.OrbitTransport
import D5.S3.Geometry.Polygons.CompatibleTriangulations.SignPatterns.ReductionSort

namespace CompatibleTriangulations

namespace PackedSignSearch

def directedRank {n : Nat} (mask : Nat) (reflect : Bool) (i j : Fin n) : Nat :=
  ((List.finRange n).filter fun k =>
    k != i && k != j && (signsAt mask i j k != reflect)).length

def aroundPivot {n : Nat} (mask : Nat) (pivot : Fin n) (reflect : Bool) :
    Fin n → Fin n :=
  let ranks := (List.finRange n).filterMap fun i =>
    if i == pivot then none
    else some (directedRank mask reflect pivot i,i)
  let ordered := pivot :: (sortForKernel (fun a b => a.1 ≤ b.1) ranks).map Prod.snd
  fun i => ordered[i.val]?.getD pivot

def packTransformed {n : Nat} (mask : Nat) (t : Transform n) : Nat :=
  (signKeys n).foldl (fun bits (i,j,k) =>
    if signsAt mask (t.labels i) (t.labels j) (t.labels k) != t.reflection then
      bits ||| 2^(fastIndex i j k)
    else bits) 0

def canonicalCandidates {n : Nat} (mask : Nat) : List (Transform n) :=
  (List.finRange n).flatMap fun pivot =>
    if (List.finRange n).any (fun j => j != pivot &&
        let r := directedRank mask false pivot j
        r == 0 || r == n-2) then
      [⟨aroundPivot mask pivot false,false⟩,⟨aroundPivot mask pivot true,true⟩]
    else []

def representative {n : Nat} (mask : Nat) (keys : Array Nat) :
    Option (Nat × Transform n) :=
  (canonicalCandidates (n:=n) mask).findSome? fun t =>
    let key := packTransformed mask t
    if (keys.binSearch key (fun a b => a < b)).isSome then some (key,t)
    else none

end PackedSignSearch

end CompatibleTriangulations
