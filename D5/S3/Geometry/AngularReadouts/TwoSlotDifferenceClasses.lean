/- GID: D5/S3/Geometry/AngularReadouts/TwoSlotDifferenceClasses
   generality: G
   mirror-B: D5/B/S3/Geometry/AngularReadouts/TwoSlotDifferenceClasses
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The 630 unordered pairs of distinct visible slot names yield six possible guarded increment sets, with exact multiplicities. -/
import D5.S3.Geometry.AngularReadouts.TwoSlotGuardedPaths

namespace D5.S3.Geometry.AngularReadouts.TwoSlotDifferenceClasses
open FreeSlotPolynomial TwoSlotOrbit TwoSlotGuardedPaths
set_option autoImplicit false

inductive Kind | empty | single | ternary | sevenEight | oneFive | twoFour
  deriving DecidableEq, Repr

def kind (a b : Name) : Kind :=
  if active a b 3 then (if active a b 0 then .ternary else .single)
  else if active a b 1 ∧ active a b 2 then .sevenEight
  else if active a b 1 ∧ active a b 4 then .oneFive
  else if active a b 2 ∧ active a b 4 then .twoFour
  else .empty

def differences : Kind → Finset (Fin 9)
  | .empty => ∅
  | .single => {3}
  | .ternary => {0,3,6}
  | .sevenEight => {7,8}
  | .oneFive => {1,5}
  | .twoFour => {2,4}

private def code (s : Name) := 8*s.val.1.val+s.val.2.val

theorem unique_code : ∀ s t : Name, code s=code t ↔ s=t := by decide +kernel

def count (k : Kind) := (Finset.univ.filter (fun (p : Name × Name) =>
  code p.1<code p.2 ∧ kind p.1 p.2=k)).card

theorem table : ∀ (a b : Name) (d : Fin 9), possible a b d ↔ d ∈ differences (kind a b) := by decide +kernel

theorem counts : count .empty=259 ∧ count .single=168 ∧ count .ternary=56 ∧
    count .sevenEight=49 ∧ count .oneFive=49 ∧ count .twoFour=49 := by decide +kernel

end D5.S3.Geometry.AngularReadouts.TwoSlotDifferenceClasses
