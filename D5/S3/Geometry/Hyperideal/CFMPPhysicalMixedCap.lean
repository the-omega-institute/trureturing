/- GID: D5/S3/Geometry/Hyperideal/CFMPPhysicalMixedCap
   generality: I
   mirror-B: D5/B/S3/Geometry/Hyperideal/CFMPPhysicalMixedCap
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact physical face-row cap certificate and all-upper cube Gram ledger. -/

import Init
namespace PhysicalSpliceCorner
def table : List (List Int × Int) := [([29, 29, 29, 29, 29],2012),([29, 29, 29, 29, 34],1935),([29, 29, 29, 29, 60],1614),([29, 29, 29, 34, 29],1935),([29, 29, 29, 60, 29],1614),([29, 29, 29, 60, 34],1601),([29, 29, 29, 60, 60],1505),([29, 29, 34, 29, 29],1935),([29, 29, 60, 29, 29],1614),([29, 29, 60, 29, 34],1565),([29, 29, 60, 29, 60],1351),([29, 60, 29, 29, 29],1614),([29, 60, 29, 29, 60],644),([29, 60, 29, 60, 29],1351),([29, 60, 29, 60, 60],644),([29, 60, 60, 29, 29],1505),([29, 60, 60, 29, 60],644),([34, 29, 29, 29, 29],2466),([34, 29, 29, 60, 29],1996),([60, 29, 29, 29, 29],3843),([60, 29, 29, 29, 60],3215),([60, 29, 29, 34, 29],3720),([60, 29, 29, 60, 29],3215),([60, 29, 60, 29, 29],3215),([60, 60, 29, 29, 29],3215),([60, 60, 29, 29, 60],2163)]
def owners : List (List (Nat × Int)) := [[(19,1),(19,1),(19,2),(22,1),(22,1)],[(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,3),(0,4),(0,4),(0,4),(0,4),(0,4),(0,6),(0,7),(0,7),(0,7),(0,9),(0,9),(0,9),(0,21),(0,27),(1,1),(1,2),(1,5),(4,1),(4,1),(4,1),(4,2),(4,3),(5,1),(5,1)],[(0,1),(0,1),(0,2),(0,4),(0,5),(0,6),(0,11),(0,11),(0,32),(0,35),(2,1),(2,3),(4,2),(4,3),(6,1),(11,1),(11,1),(11,3),(11,3),(13,1),(13,1),(13,1),(14,1)],[(0,2),(0,8)],[(17,2),(17,6),(18,2)],[(0,2),(0,8)],[(19,1),(19,2),(20,1),(24,1),(25,1)],[(0,1),(0,1),(0,1),(0,2),(0,4),(0,4),(0,6),(0,6),(0,7),(0,9),(0,10),(0,19),(0,30),(2,1),(2,3),(3,1),(3,7),(11,2),(11,2),(11,4)],[(0,1),(0,1),(0,3),(0,4),(0,5)],[(19,1),(19,1),(21,1),(21,1),(24,2)],[(0,1),(0,1),(0,5),(0,7)],[(0,1),(0,1),(0,1),(0,1),(0,1),(0,2),(2,1),(11,1),(11,2),(12,1)],[(0,1),(0,1),(0,2),(0,2),(0,3),(0,7),(0,11),(0,12),(0,23),(2,2),(2,2),(11,2)],[(0,2),(0,4),(7,2),(11,4)],[(0,2),(0,8),(0,14),(0,34),(7,2),(7,6),(11,2)],[(0,1),(0,2),(0,2),(0,4),(0,24),(2,1),(2,2),(8,2),(11,1),(11,1),(15,1),(16,1)],[(0,1),(0,1),(0,3),(0,5),(0,7),(2,1),(8,1),(10,1)],[(0,1),(0,1),(0,1),(0,4),(0,9),(11,2)],[(0,6),(0,8),(0,38),(8,2),(11,1),(11,3),(15,1),(15,1)],[(0,1),(0,1),(0,5),(0,11),(8,2)],[(19,1),(19,1),(19,2),(23,1),(23,1)],[(0,1),(0,1),(0,1),(0,1),(0,1),(0,1),(0,2),(0,3),(0,4),(0,4),(0,6),(0,7),(0,8),(0,20),(8,2),(8,2)],[(0,1),(0,1),(0,1),(0,2),(0,2),(0,3)],[(19,1),(19,3),(23,1),(23,1)],[(0,1),(0,1),(0,1),(0,1),(0,1),(0,4),(0,4),(0,7),(0,7),(0,9),(0,26),(1,1),(1,2),(1,5),(8,1),(8,1),(9,1),(9,1)]]
def lo (q : Int) : Int :=
  let t := 355 * q
  let m : Int := 1130000
  87178291200*m^14 - 43589145600*t^2*m^12 + 3632428800*t^4*m^10 -
  121080960*t^6*m^8 + 2162160*t^8*m^6 - 24024*t^10*m^4 + 182*t^12*m^2 - t^14
def den : Int := 87178291200*1130000^14
def ga (x a b : Int) := 20*(x*x+a*a+b*b-400)+2*x*a*b
def ok (x a b d e q : Int) : Bool :=
  let P := 20*(a*d+b*e)+x*(a*e+b*d)-20*(x*x-400)
  decide (0 < lo q ∧ (P ≤ 0 ∨ P*P*den*den < ga x a b * ga x d e * lo q*lo q))
def choose (n : Int) : List Int := [20,n]
def check (p : List Int × Int) : Bool :=
  match p with
  | ([x,a,b,d,e],q) =>
    (choose a).all fun A => (choose b).all fun B =>
    (choose d).all fun D => (choose e).all fun E => ok x A B D E q
  | _ => false
def value (lst : List (Nat × Int)) : Int :=
  (lst.map (fun (i,n) => n * ((table[i]?).getD ([],0)).2)).sum
set_option maxRecDepth 10000 in
set_option maxHeartbeats 8000000 in
theorem all_physical_corner_rows : table.all check = true := by decide
set_option maxRecDepth 10000 in
set_option maxHeartbeats 1000000 in
theorem all_25_physical_owner_sums :
    owners.length = 25 ∧ owners.all (fun o => decide (20000 < value o)) = true := by decide
#print axioms all_physical_corner_rows
#print axioms all_25_physical_owner_sums
end PhysicalSpliceCorner
namespace PhysicalGramCube
def gram (x o a b d e : Int) : Int :=
  x*x+o*o+a*a+b*b+d*d+e*e-1-x*x*o*o-a*a*e*e-b*b*d*d+
  2*(x*a*b+x*d*e+o*a*d+o*b*e+x*b*o*d+x*e*o*a+a*b*d*e)
def options : List Int := [1,3]
theorem all_nonnegative :
  (options.all fun x => options.all fun o => options.all fun a =>
    options.all fun b => options.all fun d => options.all fun e =>
      decide (0 ≤ gram x o a b d e)) = true := by decide
theorem positive_weight_corner : gram 3 3 3 3 3 3 = 512 := by decide
#print axioms all_nonnegative
#print axioms positive_weight_corner
end PhysicalGramCube
