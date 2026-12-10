/- GID: D5/S3/Geometry/Hyperideal/ProjectiveVolume/LiteralCarrierEdgeStars
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/ProjectiveVolume/LiteralCarrierEdgeStars
   mirror-E: none(waiver:scoped-research-bridge)
   anchors: []
   utility: none
   digest: The fixed 160-tetrahedron pairing gives exact cyclic stars and ordered endpoint fibers. -/
import Init
namespace D5.S3.Geometry.Hyperideal.ProjectiveVolume.LiteralCarrierEdgeStars
def p : Array (Array Nat) := #[#[0,1,2,3,4,41,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,5,68,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,42,69,70,71,72,73,74,75,76,77,78,79],#[1,2,0,15,38,35,20,13,12,16,30,24,21,5,25,29,10,18,3,26,37,23,32,17,6,36,27,22,11,14,4,19,8,9,28,33,39,7,31,34,41,42,40,55,78,75,60,53,52,56,70,64,61,45,65,69,50,58,43,66,77,63,72,57,46,76,67,62,51,54,44,59,48,49,68,73,79,47,71,74],#[30,10,4,7,19,3,26,38,24,37,14,39,17,25,16,18,0,5,8,34,2,27,6,28,35,12,33,29,32,20,31,36,9,21,23,15,22,13,11,1,70,50,44,47,59,43,66,78,64,77,54,79,57,65,56,58,40,45,48,74,42,67,46,68,75,52,73,69,72,60,71,76,49,61,63,55,62,53,51,41],#[3,29,37,4,0,26,30,34,11,1,7,17,16,9,33,13,14,38,12,6,8,24,20,15,19,18,32,39,23,5,2,28,10,36,21,27,25,22,35,31,43,69,77,44,40,66,70,74,51,41,47,57,56,49,73,53,54,78,52,62,48,64,60,55,59,58,72,79,63,45,42,68,50,76,61,67,65,46,75,71]]
def perm (f t : Nat) := (p[f]!)[t]!
def ip : Array (Array Nat) := #[#[0,1,2,3,4,41,6,7,8,9,10,11,12,13,14,15,16,17,18,19,20,21,22,23,24,25,26,27,28,29,30,31,32,33,34,35,36,37,38,39,40,5,68,43,44,45,46,47,48,49,50,51,52,53,54,55,56,57,58,59,60,61,62,63,64,65,66,67,42,69,70,71,72,73,74,75,76,77,78,79],#[2,0,1,18,30,13,24,37,32,33,16,28,8,7,29,3,9,23,17,31,6,12,27,21,11,14,19,26,34,15,10,38,22,35,39,5,25,20,4,36,42,40,41,58,70,53,64,77,72,73,56,68,48,47,69,43,49,63,57,71,46,52,67,61,51,54,59,66,74,55,50,78,62,75,79,45,65,60,44,76],#[16,39,20,5,2,17,22,3,18,32,1,38,25,37,10,35,14,12,15,4,29,33,36,34,8,13,6,21,23,27,0,30,28,26,19,24,31,9,7,11,56,79,60,45,42,57,62,43,58,72,41,78,65,77,50,75,54,52,55,44,69,73,76,74,48,53,46,61,63,67,40,70,68,66,59,64,71,49,47,51],#[4,9,30,0,3,29,19,10,20,13,32,8,18,15,16,23,12,11,25,24,22,34,37,28,21,36,5,35,31,1,6,39,26,14,7,38,33,2,17,27,44,49,70,40,43,69,77,50,60,53,72,48,58,55,56,63,52,51,65,64,62,74,59,68,61,76,45,75,71,41,46,79,66,54,47,78,73,42,57,67]]
def inP (f t : Nat) := (ip[f]!)[t]!
def step (a b i : Nat) := inP a (perm b i)
def orbitRows : List (Nat × Nat × List Nat) := [(0,1,[0,1,2]),(0,1,[3,15,29,14,25,36,39,34,28,11,24,6,20,37,7,13,41,68,51,64,46,60,77,47,53,45,75,73,49,56,50,70,44,78,71,59,66,67,62,72,48,52,61,63,57,58,43,55,69,54,65,76,79,74,42,40,5,35,33,9,16,10,30,4,38,31,19,26,27,22,32,8,12,21,23,17,18]),(0,2,[0,30,31,36,22,6,26,33,21,27,29,20,2,4,19,34,23,28,32,9,37,13,25,12,17,41,50,54,56,40,70,71,76,62,46,66,73,61,67,69,60,68,72,49,77,53,65,52,57,45,43,47,78,51,79,5,3,7,38,11,39,1,10,14,16]),(0,2,[8,24,35,15,18]),(0,2,[42,44,59,74,63]),(0,2,[48,64,75,55,58]),(0,3,[0,3,4]),(0,3,[1,29,41,69,45,66,72,50,47,74,61,64,59,62,60,48,51,57,78,75,67,79,71,42,77,46,70,68,63,55,53,49,5,26,32,10,7,34,21,24,19,6,30,2,37,22,20,8,11,17,38,35,27,39,31,28,23,15,13,9]),(0,3,[12,16,14,33,36,25,18]),(0,3,[40,43,44]),(0,3,[52,56,54,73,76,65,58]),(1,2,[0,10,29,6,19,39]),(1,2,[1,16,2,30,38,28,22,24,5,18,32,33,12,23,34,21,26,35,3,37,7,4,31,25,8,11,36,27,15,17,13,14,9,20]),(1,2,[40,50,69,46,59,79]),(1,2,[41,56,42,70,78,68,62,64,45,58,72,73,52,63,74,61,66,75,43,77,47,44,71,65,48,51,76,67,55,57,53,54,49,60]),(1,3,[0,18,8,28,21,11,23,3,30,1,15,7,39,38,5,19,24,31,34,12,9]),(1,3,[2,20,32,16,29,13,33,25,17,4]),(1,3,[6,10,37,27,36,14,35,26,22]),(1,3,[40,58,48,68,61,51,63,43,70,41,55,47,79,78,45,59,67,76,54,75,66,62,46,50,77,64,71,74,52,49]),(1,3,[42,60,72,56,69,53,73,65,57,44]),(2,3,[0,5,6]),(2,3,[1,27,11,12,14,26,28,34,33,31,23,35,21,8,38,24,4,16,10,3,2,9,39,30,20,18,25,15,37,36,13,32]),(2,3,[7,19,22,29,17]),(2,3,[40,45,46]),(2,3,[41,67,51,52,54,66,68,74,73,71,63,75,61,48,78,64,44,56,50,43,42,49,79,70,60,58,65,55,77,62,69,57,47,59,76,53,72])]
def faceMove (f i : Nat) := if i < 80 then 80 + perm f i else inP f (i - 80)

def tour (b : Nat) (r : List Nat) : List Nat :=
  r.flatMap fun t => [t,faceMove b t]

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
    ([(0,1),(0,2),(0,3),(1,2),(1,3),(2,3)].all fun (a,b) => partition a b) = true := by decide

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
