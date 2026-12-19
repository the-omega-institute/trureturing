/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/LiteralCarrierEdgeStars
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/LiteralCarrierEdgeStars
   mirror-E: none(waiver:scoped-research-bridge)
   anchors: []
   utility: none
   digest: The fixed 160-tetrahedron pairing gives exact cyclic stars and ordered endpoint fibers. -/
import D5.S3.Geometry.Hyperideal.PhysicalCap.CFMPActualLowerMargin
namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.LiteralCarrierEdgeStars
open CFMPMixedSplice (orbitRows faceMove pairs)
open CFMPPositiveCore (sectors)

def tour (b : Nat) (r : List Nat) : List Nat :=
  sectors (0,b,r)

def seam (a b t : Nat) := if t < 80 then b else a
def reverseSeam (a b t : Nat) := if t < 80 then a else b

def closedSucc (w : List Nat) := w.drop 1 ++ w.take 1

def cyclicStar (a b : Nat) (r : List Nat) : Bool :=
  let w := tour b r
  (!w.isEmpty) && (w.length == 2*r.length) && (w.eraseDups.length == w.length) &&
    (w.all (· < 160)) &&
    ((w.zip (closedSucc w)).all fun (t,u) =>
      faceMove (seam a b t) t == u && faceMove (reverseSeam a b u) u == t &&
      ((decide (t < 80)) != (decide (u < 80))))

def toursFor (a b : Nat) : List (List Nat) :=
  (orbitRows.filter (fun (c,d,_) => a == c && b == d)).map (fun (_,_,r) => tour b r)

def partition (a b : Nat) : Bool :=
  let w := (toursFor a b).flatten
  (w.length == 160) && ((List.range 160).all w.contains)

set_option maxRecDepth 20000
set_option maxHeartbeats 16000000

theorem actual_sorted_stars :
    orbitRows.length = 25 ∧
      (orbitRows.all fun (a,b,r) => cyclicStar a b r) = true := by decide

theorem actual_occurrence_partition :
    (pairs.all fun (a,b) => partition a b) = true := by decide

def endpoints (a b : Nat) := ([0,1,2,3] : List Nat).filter (fun v => v != a && v != b)

def endpointFlags (a b : Nat) (w : List Nat) : List (Nat × Nat) :=
  (endpoints a b).flatMap fun v => w.map (fun t => (t,v))

def endpointStep (f : Nat) (tv : Nat × Nat) : Nat × Nat := (faceMove f tv.1,tv.2)

theorem endpointStep_preserves_color (f : Nat) (tv : Nat × Nat) :
    (endpointStep f tv).2 = tv.2 := rfl

def endpointAudit (a b : Nat) (r : List Nat) : Bool :=
  let w := tour b r
  let e := endpoints a b
  let fw := endpointFlags a b w
  (e.length == 2) && (fw.eraseDups.length == 2*w.length) &&
    (e.all fun v => (w.zip (closedSucc w)).all fun (t,u) =>
      endpointStep (seam a b t) (t,v) == (u,v) &&
      endpointStep (reverseSeam a b u) (u,v) == (t,v))

theorem consecutive_endpoint_flags :
    (orbitRows.all fun (a,b,r) => endpointAudit a b r) = true := by decide

theorem literal_totals :
    ((orbitRows.map fun (a,b,r) => (tour b r).length).sum = 960) ∧
    ((orbitRows.map fun (a,b,r) => (endpoints a b).length).sum = 50) ∧
    ((orbitRows.map fun (a,b,r) => (endpointFlags a b (tour b r)).length).sum = 1920) := by decide

#print axioms actual_sorted_stars
#print axioms actual_occurrence_partition
#print axioms consecutive_endpoint_flags
#print axioms literal_totals
end D5.S3.Geometry.Hyperideal.ProjectiveVolume.LiteralCarrierEdgeStars
