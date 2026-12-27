import D5.S0.Computability.WordNetwork.BiTagUniversalSearch
import D5.S0.Computability.WordNetwork.BiTagConcreteEvaln
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S0.Computability.WordNetwork.BiTagUniversalSearch

open Turing.ToPartrec
open _root_.D5.S0.Computability.WordNetwork
open _root_.D5.S0.Computability.WordNetwork.BiTagUniversalSearch
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private abbrev readoutSignature : Signature :=
  signature Unit (fun _ => Code) (fun _ => Code)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => Code.zero) (fun e => nomatch e)

namespace FromProbe

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ _ c => fromProbe c) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law R := ∀ {p : Code}, ProbeSpec p → BiTagUniversalSource.Universal (R.readout () () p)

private theorem rejected : ¬ arena.Law erased := by
  intro law
  have spec := BiTagBoundedProbe.probe_spec BiTagConcreteEvaln.bounded_body_correct
  have bad := law spec 1
  have answer : (Nat.Partrec.Code.ofNatCode 1).eval 0 = Part.some 1 := by
    apply Part.eq_some_iff.mpr
    apply Nat.Partrec.Code.evaln_sound (k := 1)
    simp [Nat.Partrec.Code.ofNatCode, Nat.Partrec.Code.evaln, Option.mem_def, guard]
  change Code.zero.eval [1] = List.singleton <$> (Nat.Partrec.Code.ofNatCode 1).eval 0 at bad
  have impossible : Part.some [0] = Part.some (List.singleton (1 : Nat)) := by
    simpa only [Code.zero_eval, Part.pure_eq_some, answer, Part.map_eq_map, Part.map_some] using bad
  cases Part.some_injective impossible

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨(), Code.zero', Code.succ, ?_⟩
  change fromProbe Code.zero' ≠ fromProbe Code.succ
  decide

def family : Registration arena (type_of% @from_probe_universal) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@from_probe_universal, erased, rejected⟩
  sensitivity := sensitivity arena.Law actual erased rejected
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@from_probe_universal) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagUniversalSearch.from_probe_universal.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagUniversalSearch.FromProbe.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ _ c => fromProbe c) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagUniversalSearch
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FromProbe

end

end Reg.D5.S0.Computability.WordNetwork.BiTagUniversalSearch
