/- GID: D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixMixedData
   generality: G
   mirror-B: D5/B/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixMixedData
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixStability.cap25_downsets_of_certificate; instance=D5/S0/FiniteGeometry/JohnsonRaviLowResidues/TwentySixMixedData.minorityProfiles
   digest: Finite mixed-section rows and nested occupancy data at cap twenty-five. -/

import Lean
import D5.S0.FiniteGeometry.JohnsonRaviLowResidues.TwentyFiveMixedCertificate

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

abbrev Profile := Nat × Nat × Nat × Nat × Nat

structure Slice where
  bits : Nat
  mass : Nat
  dx : Nat
  dy : Nat
  dz : Nat
  deriving Inhabited

def below (a b : Slice) : Bool := a.bits &&& b.bits == a.bits

def partialLine (n : Nat) : Nat := if n == 1 || n == 2 then 1 else 0

def rankTwo : List Slice :=
  (List.range 4).flatMap fun a =>
    (List.range (a+1)).flatMap fun b =>
      (List.range (b+1)).map fun c =>
        ⟨(2^a-1) ||| ((2^b-1) <<< 3) ||| ((2^c-1) <<< 6),
         a+b+c, partialLine a+partialLine b+partialLine c, a-c, 0⟩

def rankThree : List Slice :=
  rankTwo.flatMap fun b =>
    (rankTwo.filter (below b)).flatMap fun a =>
      (rankTwo.filter (fun c => below c b)).map fun c =>
        ⟨a.bits ||| (b.bits <<< 9) ||| (c.bits <<< 18), a.mass+b.mass+c.mass,
         a.dx+b.dx+c.dx, a.dy+b.dy+c.dy, a.mass-c.mass⟩

def byMass : Array (List Slice) :=
  (List.range 28 |>.map fun n => rankThree.filter (fun s => s.mass == n)).toArray

def realized (profile : Profile) : Bool :=
  let (n, x, y, z, w) := profile
  (List.range (n+1)).any fun m =>
    let a := (n-m+w)/2
    let c := a-w
    a+m+c == n && a-c == w && c ≤ m && m ≤ a &&
    (byMass.getD a []).any fun upper =>
      upper.dx ≤ x && upper.dy ≤ y && upper.dz ≤ z &&
      (byMass.getD m []).any fun middle =>
        below middle upper &&
        upper.dx+middle.dx ≤ x && upper.dy+middle.dy ≤ y && upper.dz+middle.dz ≤ z &&
        (byMass.getD c []).any fun lower =>
          below lower middle &&
          upper.dx+middle.dx+lower.dx == x &&
          upper.dy+middle.dy+lower.dy == y &&
          upper.dz+middle.dz+lower.dz == z

def minorityProfiles : List Profile :=
  [
   (16, 1, 9, 9, 9),
   (16, 2, 8, 9, 9),
   (16, 2, 8, 10, 10),
   (16, 2, 9, 9, 9),
   (16, 2, 9, 9, 10),
   (16, 4, 8, 8, 9),
   (16, 5, 8, 8, 9),
   (16, 6, 6, 8, 9),
   (16, 6, 6, 8, 10),
   (16, 6, 6, 9, 9),
   (16, 6, 8, 8, 8),
   (17, 1, 9, 9, 9),
   (17, 2, 9, 10, 10),
   (17, 3, 8, 10, 10),
   (17, 3, 9, 9, 9),
   (17, 3, 9, 9, 10),
   (17, 4, 8, 9, 9),
   (17, 5, 7, 9, 9),
   (17, 5, 8, 8, 9),
   (17, 6, 6, 9, 9),
   (17, 6, 7, 8, 9),
   (17, 6, 8, 8, 8),
   (17, 7, 7, 7, 9),
   (17, 7, 7, 8, 8),
   (17, 7, 8, 8, 8),
   (18, 0, 9, 9, 9),
   (18, 2, 9, 10, 10),
   (18, 2, 10, 10, 10),
   (18, 3, 8, 10, 10),
   (18, 3, 9, 9, 10),
   (18, 4, 7, 10, 10),
   (18, 4, 7, 11, 11),
   (18, 4, 8, 9, 10),
   (18, 4, 8, 10, 10),
   (18, 4, 9, 9, 9),
   (18, 4, 9, 9, 10),
   (18, 4, 9, 9, 11),
   (18, 6, 6, 9, 9),
   (18, 6, 8, 8, 8),
   (18, 7, 8, 8, 8)
  ]

set_option maxRecDepth 8192 in
set_option maxHeartbeats 0 in
theorem checked_geometry : minorityProfiles.all (fun p => !realized p) = true := by
  decide +kernel


end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

namespace D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed

abbrev Triple := Nat × Nat × Nat

def p3 (n : Nat) : Nat :=
  (#[0,3,5,6,8,9,9,10,10,9,11,12,12,13,13,12,12,11,9,10,10,9,9,8,6,5,3,0] :
    Array Nat).getD n 0

def p4 (n : Nat) : Nat :=
  (#[0,4,7,9,12,14,15,17,18,18,21,23,24,26,27,27,28,28,27,29,30,30,31,31,
     30,30,29,27,30,32,33,35,36,36,37,37,36,38,39,39,40] :
    Array Nat).getD (min n (81-n)) 0

def add (x y : Triple) : Triple := (x.1+y.1,x.2.1+y.2.1,x.2.2+y.2.2)
def sub (x y : Triple) : Triple := (x.1-y.1,x.2.1-y.2.1,x.2.2-y.2.2)
def le (x y : Triple) : Bool := x.1 ≤ y.1 && x.2.1 ≤ y.2.1 && x.2.2 ≤ y.2.2
def sum (x : Triple) : Nat := x.1+x.2.1+x.2.2
def spread (x : Triple) : Nat := max x.1 (max x.2.1 x.2.2) - min x.1 (min x.2.1 x.2.2)
def vertical (a b c : Triple) : Nat :=
  spread (a.1,b.1,c.1) + spread (a.2.1,b.2.1,c.2.1) + spread (a.2.2,b.2.2,c.2.2)

def sections (n total : Nat) : List (Triple × Nat) :=
  (List.range (n / 3 + 1)).flatMap fun a =>
    let lo := max a (n-a-27)
    let hi := (n-a)/2
    (List.range (hi+1-lo)).filterMap fun i =>
      let b := lo+i
      let c := n-a-b
      let d := c-a
      if d ≤ 25 && d + p3 a + p3 b + p3 c ≤ total then some ((a,b,c),d) else none

def pairs (ds : List Triple) (totals : Triple) : List Triple :=
  (ds.flatMap fun a => ds.filterMap fun b =>
    if le (add a b) totals then some (add a b) else none).eraseDups

def possible (ds : List Triple) (totals : Triple) : Bool :=
  let ps := pairs ds totals
  ps.any fun p => ps.contains (sub totals p)

def occupancies (m : Nat) : List Triple :=
  let a := 81-m
  (List.range (41-(a-25))).flatMap fun i =>
    let u := a-25+i
    (List.range (41-u)).filterMap fun j =>
      let v := u+j
      if p4 a+p4 u+p4 v ≤ 100 then some (a,u,v) else none

def lower (x : Triple) : Triple := (p4 x.1,p4 x.2.1,p4 x.2.2)

def sectionsCost (s : Triple) (d : Nat) : Nat := d + p3 s.1 + p3 s.2.1 + p3 s.2.2

def totalsFor (sizes : Triple) : List Triple :=
  let (x,y,z) := lower sizes
  (List.range (101-x-y-z)).flatMap fun p =>
    (List.range (101-x-p-y-z)).flatMap fun q =>
      (List.range (101-x-p-y-q-z)).map fun r =>
        (x+p,y+q,z+r)

def ValidRow (sizes totals a b c : Triple) (i j k : Nat) : Prop :=
  (a,i) ∈ sections sizes.1 totals.1 ∧
  (b,j) ∈ sections sizes.2.1 totals.2.1 ∧
  (c,k) ∈ sections sizes.2.2 totals.2.2 ∧
  i+j+k ≤ 25 ∧ vertical a b c ≤ 25

def AdmitsDirection (sizes totals d : Triple) : Prop :=
  ∃ a b c : Triple, ValidRow sizes totals a b c d.1 d.2.1 d.2.2

def sortFour (a b c d : Nat) : Nat × Nat × Nat × Nat :=
  let x := max (min a b) (min c d)
  let y := min (max a b) (max c d)
  (min (min a b) (min c d), min x y, max x y, max (max a b) (max c d))

def minorityProfile (n : Nat) (a b c d : Triple) : Profile :=
  (n, sortFour a.2.1 b.2.1 c.2.1 d.2.1)

def reaches (ds : List Triple) (totals : Triple) : Bool :=
  (ds.any fun d => totals.1 ≤ 4*d.1) &&
  (ds.any fun d => totals.2.1 ≤ 4*d.2.1) && (ds.any fun d => totals.2.2 ≤ 4*d.2.2)

/-- Lower cost of an axis, including the section floors shared by all axes. -/
def rowRequirements (sizes : Triple) : List (Triple × Triple) :=
  let l := lower sizes
  let slack := 100-sum l
  let first := sections sizes.1 (l.1+slack)
  let second := sections sizes.2.1 (l.2.1+slack)
  let third := sections sizes.2.2 (l.2.2+slack)
  List.eraseDups <| first.flatMap fun (a,i) =>
    let p := max l.1 (sectionsCost a i)
    second.flatMap fun (b,j) =>
      let q := max l.2.1 (sectionsCost b j)
      if i+j ≤ 25 && vertical a b b ≤ 25 then
        third.filterMap fun (c,k) =>
          let r := max l.2.2 (sectionsCost c k)
          if i+j+k ≤ 25 && sum l ≤ i+j+k+75 && p+q+r ≤ 100 && vertical a b c ≤ 25
          then some ((i,j,k),(p,q,r)) else none
      else []

def eligible (requirements : List (Triple × Triple)) (totals : Triple) : List Triple :=
  (requirements.filterMap fun (d, req) =>
    if le req totals && sum totals ≤ sum d+75 then some d else none).eraseDups

def bounds (ds : List Triple) (totals : Triple) : Bool :=
  reaches ds totals &&
    (ds.any fun d => 4*d.1 ≤ totals.1) &&
    (ds.any fun d => 4*d.2.1 ≤ totals.2.1) &&
    (ds.any fun d => 4*d.2.2 ≤ totals.2.2)

def checkTotals (sizes : Triple) (requirements : List (Triple × Triple)) (totals : Triple) : Bool :=
  let ds := eligible requirements totals
  if !bounds ds totals || !possible ds totals then true else
    ds.all fun a => ds.all fun b => ds.all fun c =>
      let sum3 := add (add a b) c
      let d := sub totals sum3
      !le sum3 totals || !ds.contains d || minorityProfiles.contains (minorityProfile sizes.2.1 a b c d)

def checkCoarse (sizes : Triple) (requirements : List (Triple × Triple)) : Bool :=
  !reaches (requirements.map Prod.fst) (lower sizes) ||
    (totalsFor sizes).all (checkTotals sizes requirements)

/-- Each high-spread row must have a compatible partner in both other sections. -/
def hasPartners (l₁ l₂ l₃ : Nat) (xs ys zs : List (Triple × Nat)) : Bool :=
  xs.any fun (a,i) =>
    let p := max l₁ (sectionsCost a i)
    let partner := fun l other (row : Triple × Nat) =>
      let (b,j) := row
      i+j ≤ 25 && p + max l (sectionsCost b j) + other ≤ 100 && vertical a b b ≤ 25
    l₁ ≤ 4*i && ys.any (partner l₂ l₃) && zs.any (partner l₃ l₂)

def quick (sizes : Triple) : Bool :=
  let l := lower sizes
  let slack := 100-sum l
  let xs := sections sizes.1 (l.1+slack)
  let ys := sections sizes.2.1 (l.2.1+slack)
  let zs := sections sizes.2.2 (l.2.2+slack)
  hasPartners l.1 l.2.1 l.2.2 xs ys zs &&
    hasPartners l.2.1 l.1 l.2.2 ys xs zs &&
    hasPartners l.2.2 l.1 l.2.1 zs xs ys

def checkSize (sizes : Triple) : Bool :=
  !quick sizes || checkCoarse sizes (rowRequirements sizes)

end D5.S0.FiniteGeometry.JohnsonRaviSmallShiftMaximum.LowResidues.Distance26Mixed
