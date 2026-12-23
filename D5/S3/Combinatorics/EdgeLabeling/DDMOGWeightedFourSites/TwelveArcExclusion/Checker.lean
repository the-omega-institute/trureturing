/- GID: D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFourSites/TwelveArcExclusion/Checker
   generality: I
   mirror-B: none(waiver:internal-proof-component)
   mirror-E: none(waiver:helper-for-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=consumer=D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFourSites/TwelveArcExclusion.four_sites_thirteen_le; instance=D5/S3/Combinatorics/EdgeLabeling/DDMOGWeightedFourSites/TwelveArcExclusion/ReplayThreeNineMixed.check_three_nine_mixed
   digest: Finite signed-word search for the two square orbits. -/

import Batteries.Tactic.OpenPrivate
import Mathlib.Data.List.Rotate
import Mathlib.Data.List.Permutation
import Mathlib.Data.Int.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites

private abbrev Digit := Nat
private abbrev Form := Int × Int × Int

private def zeroForm : Form := (0, 0, 0)
private def addForm (f g : Form) : Form := (f.1 + g.1, f.2.1 + g.2.1, f.2.2 + g.2.2)
private def negForm (f : Form) : Form := (-f.1, -f.2.1, -f.2.2)
private def subForm (f g : Form) : Form := addForm f (negForm g)
private def evaluate (f g : Form) : Int := f.1 * g.1 + f.2.1 * g.2.1 + f.2.2 * g.2.2

private def rays (r : Form) : List Form :=
  (if r.1 == 0 then [(1,0,0)] else []) ++
  (if r.2.1 == 0 then [(0,1,0)] else []) ++
  (if r.2.2 == 0 then [(0,0,1)] else []) ++
  (if r.1 * r.2.1 < 0 then [((r.2.1.natAbs : Int), (r.1.natAbs : Int), 0)] else []) ++
  (if r.1 * r.2.2 < 0 then [((r.2.2.natAbs : Int), 0, (r.1.natAbs : Int))] else []) ++
  (if r.2.1 * r.2.2 < 0 then [(0, (r.2.2.natAbs : Int), (r.2.1.natAbs : Int))] else [])

private def profilePossible (r : Form) : Bool :=
  r == zeroForm || ((0 < r.1 || 0 < r.2.1 || 0 < r.2.2) && (r.1 < 0 || r.2.1 < 0 || r.2.2 < 0))

private def observations (rs : List Form) (v : Form) : Form :=
  (evaluate v (rs[0]?.getD zeroForm), evaluate v (rs[1]?.getD zeroForm), evaluate v (rs[2]?.getD zeroForm))

private def nonpos (f : Form) : Bool := f.1 ≤ 0 && f.2.1 ≤ 0 && f.2.2 ≤ 0

private def cutoff (mixed : Bool) : Form := (if mixed then 1 else 3, 2, 1)
private def magnitudeForm (mixed : Bool) (site : Nat) : Form :=
  match site with
  | 0 => (1,0,0)
  | 1 => (1,1,0)
  | 2 => (1,1,1)
  | _ => cutoff mixed

private def wForm (mixed : Bool) (d : Digit) : Form :=
  let m := magnitudeForm mixed (d / 2)
  if d % 2 == 0 then m else negForm m

private def minority (mixed : Bool) (d : Digit) : Bool :=
  d == 6 || d == 3 || d == 5 || d == (if mixed then 0 else 1)

private def inventory (mixed : Bool) : List Digit :=
  if mixed then [0,1,1,2,2,3,4,4,5,6,7,7] else [0,0,1,2,2,3,4,4,5,6,7,7]

private def profile (mixed : Bool) (w : List Digit) : Form := w.foldl (fun f d => addForm f (wForm mixed d)) zeroForm

private def splits (n : Nat) : List Digit → List (List Digit × List Digit)
  | [] => if n == 0 then [([], [])] else []
  | a :: rest =>
    match n with
    | 0 => [([], a :: rest)]
    | k + 1 =>
      (splits k rest).map (fun (xs, ys) => (a :: xs, ys)) ++
      (splits (k+1) rest).map (fun (xs, ys) => (xs, a :: ys))

private def stepWords (xs ys : List Digit) (even : Bool) : List Digit × List Digit :=
  if even then (ys, xs.rotate 1) else (xs.rotate ((xs.length+1)/2), ys.rotate ((ys.length+1)/2))

private def prefixes (form : Digit → Form) (steps : List Digit) : List Form :=
  (steps.scanl (fun offset d => subForm offset (form d)) zeroForm).take steps.length

private abbrev Entry := Digit × Form

private def localOK (mixed : Bool) (cut : Form) (entries : List Entry) : Bool :=
  entries.all (fun (z, fz) => entries.all (fun (x, fx) =>
    if minority mixed z && x == z ^^^ 1 then !(nonpos (subForm (subForm fz fx) cut))
    else true))

private def differences (mixed : Bool) (cut : Form) (majorities minorities : List Entry) : List Form :=
  minorities.flatMap fun (z, fz) =>
    (majorities.filterMap fun (x, fx) =>
      if x == z ^^^ 1 && minority mixed z then some (subForm (subForm fz fx) cut) else none)

private def cutoffOK (mixed : Bool) (cut : Form) (same other : List Entry) : Bool :=
  same.all fun (z, fz) =>
    if minority mixed z then
      same.all fun (x, fx) =>
        if x == z ^^^ 1 then
          other.all fun (y, fy) =>
            if x == y then
              let f := subForm (subForm (subForm fz fx) fy) cut
              other.all fun (_, fp) => !(nonpos (addForm f fp))
            else true
        else true
    else true

private def unique (forms : List Form) : Bool :=
  decide forms.Nodup

private def checkWord (mixed even : Bool) (cut : Form) (forms : Array Form) (xs ys : List Digit) : Bool :=
  let (u,v) := stepWords xs ys even
  let xForms := prefixes (fun d => forms[d]!) u
  unique xForms &&
  let yForms := prefixes (fun d => forms[d]!) v
  unique yForms &&
  let xx := xs.zip xForms
  let yy := ys.zip yForms
  localOK mixed cut xx && localOK mixed cut yy &&
  let forward := differences mixed cut xx yy
  let backward := differences mixed cut yy xx
  forward.all (fun f => backward.all fun g => !(nonpos (addForm f g))) &&
  cutoffOK mixed cut xx yy && cutoffOK mixed cut yy xx

private def readoutTable (mixed : Bool) (r : Form) : Array Form :=
  (List.range 8 |>.map (fun d => observations (rays r) (wForm mixed d))).toArray

private def chooseOrders (f : Digit → Form) :
    ℕ → List Digit → Form → List Form → List (List Digit)
  | 0, _, _, _ => [[]]
  | n + 1, xs, current, seen =>
    if seen.contains current then [] else
      xs.eraseDups.flatMap fun x =>
        (chooseOrders f n (xs.erase x) (subForm current (f x)) (current :: seen)).map (x :: ·)

private def minOrders (f : Digit → Form) (xs : List Digit) (anchor : Bool) : List (List Digit) :=
  if anchor then
    match xs.min? with
    | none => [[]]
    | some x => (chooseOrders f (xs.length - 1) (xs.erase x) (subForm zeroForm (f x))
        [zeroForm]).map (x :: ·)
  else chooseOrders f xs.length xs zeroForm []

private def pack (mixed even rotateOne : Bool) (cut : Form) (forms : Array Form)
    (word : List Digit) : Option (List Digit × List Form) :=
  let shift := if even then (if rotateOne then 1 else 0) else (word.length + 1) / 2
  let offsets := prefixes (fun d => forms[d]!) (word.rotate shift)
  if unique offsets && (even || localOK mixed cut (word.zip offsets))
  then some (word, offsets) else none

private def crossOK (mixed even : Bool) (cut : Form)
    (x y : List Digit × List Form) : Bool :=
  let xx := x.1.zip (if even then y.2 else x.2)
  let yy := y.1.zip (if even then x.2 else y.2)
  (if even then (localOK mixed cut xx && localOK mixed cut yy) else true) &&
  let forward := differences mixed cut xx yy
  let backward := differences mixed cut yy xx
  forward.all (fun f => backward.all fun g => !(nonpos (addForm f g))) &&
  cutoffOK mixed cut xx yy && cutoffOK mixed cut yy xx

private def survivors (mixed : Bool) (n : Nat) (left right : List Digit) : Bool :=
  let r := profile mixed left
  profilePossible r &&
  let cut := observations (rays r) (cutoff mixed)
  let forms := readoutTable mixed r
  let even := n == 6
  let f := fun d => forms[d]!
  let same := (minOrders f left true).filterMap (pack mixed even true cut forms)
  let other := (minOrders f right (n != 6)).filterMap (pack mixed even false cut forms)
  same.any (fun xs => other.any fun ys => crossOK mixed even cut xs ys)

private def allProfiles (mixed : Bool) (n : Nat) :=
  (splits n (inventory mixed)).eraseDups.filter (profilePossible ∘ profile mixed ∘ Prod.fst)

private def full (mixed : Bool) (n : Nat) : Bool :=
  (allProfiles mixed n).any fun (x,y) => survivors mixed n x y



end D5.S3.Combinatorics.EdgeLabeling.DDMOGWeightedFourSites
