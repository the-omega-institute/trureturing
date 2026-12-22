import D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Orbits.MostafaOrbits
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The packed-slot readout in the subdivision-code decoding theorem. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Orbits.MostafaOrbits

open MostafaLeaf MostafaSubdivision LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev signature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun k => Code k (k + 1))
    (fun _ => List ℕ)

private def actual : Realization signature :=
  realize signature (fun _ _ c => serialCode c) (fun e => nomatch e)

private def constant : Realization signature :=
  realize signature (fun _ _ _ => [1, 1]) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {k : ℕ} (c : Code k (k + 1)), k ≤ 16 →
    (∀ i, c.extra i < 16) → decodeKey k (R.readout () k c) = some c

private def zeroCode : Code 1 2 := ⟨fun _ => 0, fun _ => 0, fun _ => 0⟩
private def oneCode : Code 1 2 := ⟨fun _ => 0, fun _ => 0, fun _ => 1⟩

private theorem constantFails : ¬ arena.Law constant := by
  intro h
  have hsmall : ∀ i, zeroCode.extra i < 16 := fun _ => by
    change (0 : ℕ) < 16
    decide
  have hslot := congrArg (Option.map (fun c : Code 1 2 => c.extra 0))
    (h zeroCode (by decide) hsmall)
  change some 1 = some 0 at hslot
  cases hslot

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨1, zeroCode, oneCode, ?_⟩
  change serialCode zeroCode ≠ serialCode oneCode
  decide

def family : Registration arena (type_of% @decodeKey_serial) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@decodeKey_serial, constant, constantFails⟩
  sensitivity :=
    Reg.Support.SingleDependentReadout.sensitivity arena.Law actual constant constantFails
  dependence := dependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@decodeKey_serial) (Realization signature) Unit Unit where
  unitName := `MostafaLeaf.decodeKey_serial.__information_unit
  realizationName := ``family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ c => serialCode c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Orbits.MostafaOrbits
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false
    }]
  }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Graph.Betweenness.BicyclicDumbbell.Coverage.Orbits.MostafaOrbits
