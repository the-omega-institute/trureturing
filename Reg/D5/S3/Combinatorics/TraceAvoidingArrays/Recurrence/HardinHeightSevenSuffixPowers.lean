import Reg.Support.SingleDependentReadout
import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinHeightSevenSuffixPowers

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinHeightSevenSuffixPowers

open _root_.D5.S3.ConceptDynamics.InformationEscape
open scoped BigOperators

set_option maxRecDepth 100000
set_option maxHeartbeats 3000000

namespace SuffixStepsAudit

open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinHeightSevenSuffixPowers

open _root_.D5.S3.Combinatorics.TraceAvoidingArrays.HardinHeightSevenPrefixPowers
  (asPowerTable quotientTransfer c7QuotientRows)

abbrev signature : DependentFamily.Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => Fin 49) (fun _ => Fin 50 → ℤ)

def actual : DependentFamily.Realization signature :=
  DependentFamily.realize signature
    (fun _ _ k => asPowerTable c7Powers k)
    (fun anchor => nomatch anchor)

def arena : DependentFamily.Arena where
  signature := signature
  Law := fun R => ∀ k : Fin 48,
    R.readout () () k.succ =
      (quotientTransfer c7QuotientRows).mulVec
        (asPowerTable c7Powers k.castSucc)

abbrev sourceScope := type_of% (@heightSevenSteps)

theorem source_bridge : sourceScope ↔ arena.Law actual := Iff.rfl

def altered : DependentFamily.Realization signature :=
  DependentFamily.realize signature
    (fun _ _ _ _ => 0)
    (fun anchor => nomatch anchor)

theorem altered_fails : ¬ arena.Law altered := by
  intro h
  have eq := (heightSevenSteps 0).trans (h 0).symm
  have atFirst := congrFun eq 0
  have nonzero : asPowerTable c7Powers 1 0 ≠ 0 := by decide +kernel
  exact nonzero atFirst

theorem actual_dependence : DependentFamily.ObservationalDependence signature actual := by
  intro role
  cases role
  refine ⟨(), 0, 1, ?_⟩
  intro eq
  have atFirst := congrFun eq 0
  have different : asPowerTable c7Powers 0 0 ≠ asPowerTable c7Powers 1 0 := by
    decide +kernel
  exact different atFirst

def family : DependentFamily.Registration arena sourceScope where
  actual := actual
  bridge := source_bridge
  variation := ⟨source_bridge.mp (@heightSevenSteps), altered, altered_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual altered altered_fails
  dependence := actual_dependence

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@heightSevenSteps) (DependentFamily.Realization signature) Unit Unit where
  unitName := `D5.S3.Combinatorics.TraceAvoidingArrays.HardinHeightSevenSuffixPowers.heightSevenSteps.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinHeightSevenSuffixPowers.SuffixStepsAudit.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (DependentFamily.realize signature
    (fun _ _ k => asPowerTable c7Powers k)
    (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinHeightSevenSuffixPowers
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SuffixStepsAudit

end Reg.D5.S3.Combinatorics.TraceAvoidingArrays.Recurrence.HardinHeightSevenSuffixPowers
