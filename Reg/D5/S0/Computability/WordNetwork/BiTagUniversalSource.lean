import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S0.Computability.WordNetwork.BiTagUniversalSource

namespace Reg.D5.S0.Computability.WordNetwork.BiTagUniversalSource

open _root_.D5.S0.Computability.WordNetwork.BiTagUniversalSource
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open Turing PartrecToTM2

abbrev signature := Reg.Support.SingleDependentReadout.signature
  Unit (fun _ => List Alphabet) (fun _ => Option Nat)

def actual : Realization signature :=
  realize signature (fun _ _ right => decodeOutput right) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => none) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law := fun r => ∀ {right : List Alphabet} {y : Nat},
    mainTrack (ListBlank.mk right) = ListBlank.mk ((trList [y]).map some).reverse →
    r.readout () () right = some y

private def zeroTape : List Alphabet := [⟨true, fun _ => some Γ'.cons⟩]

private theorem zero_track :
    mainTrack (ListBlank.mk zeroTape) = ListBlank.mk ((trList [0]).map some).reverse := by
  simp [mainTrack, mainCell, zeroTape, trList] <;> rfl

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro law
  have impossible : (none : Option Nat) = some 0 := law zero_track
  cases impossible

private theorem actual_depends : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), zeroTape, [], ?_⟩
  change decodeOutput zeroTape ≠ decodeOutput []
  rw [decode_output zero_track]
  intro same
  have impossible : (some 0 : Option Nat) = none := same
  cases impossible

def family : Registration arena (type_of% (@decode_output)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@decode_output, rejected, rejected_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_fails
  dependence := actual_depends

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@decode_output) (Realization signature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagUniversalSource.decode_output.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagUniversalSource.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ right => decodeOutput right) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagUniversalSource
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

namespace FullTrack

abbrev signature := Reg.Support.SingleDependentReadout.signature
  Unit (fun _ => ListBlank Alphabet) (fun _ => ListBlank (Option Γ'))

def actual : Realization signature :=
  realize signature (fun _ _ tape => mainTrack tape) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => ListBlank.mk []) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law := fun r => ∃ u : ToPartrec.Code,
    (letI : Inhabited Λ' := ⟨trNormal u Cont'.halt⟩
     TM0.Supports (sourceMachine u) (support u : Set NativeLabel)) ∧
    ∀ (program : PartrecCode) (argument : Nat),
      (evaluate u (query program argument)).map (r.readout () ()) =
        (fun y => ListBlank.mk ((trList [y]).map some).reverse) <$>
          program.eval argument

private theorem rejected_fails : ¬ arena.Law rejected := by
  rintro ⟨u, _, law⟩
  let written := ListBlank.mk ((trList [0]).map some).reverse
  have expected : written ∈
      (fun y => ListBlank.mk ((trList [y]).map some).reverse) <$>
        Nat.Partrec.Code.zero.eval 0 := by
    rw [Part.map_eq_map, Part.mem_map_iff]
    refine ⟨0, ?_, rfl⟩
    change 0 ∈ Part.some (0 : Nat)
    exact Part.mem_some 0
  rw [← law Nat.Partrec.Code.zero 0, Part.mem_map_iff] at expected
  obtain ⟨_, _, observed⟩ := expected
  have empty : (ListBlank.mk [] : ListBlank (Option Γ')) = written := observed
  have impossible : (none : Option Γ') = some Γ'.cons := by
    simpa [written, trList] using congrArg ListBlank.head empty
  cases impossible

private theorem actual_depends : ObservationalDependence signature actual := by
  intro _
  refine ⟨(), ListBlank.mk zeroTape, ListBlank.mk [], ?_⟩
  change mainTrack (ListBlank.mk zeroTape) ≠ mainTrack (ListBlank.mk [])
  rw [zero_track]
  intro same
  have marked : (ListBlank.mk ((trList [0]).map some).reverse : ListBlank (Option Γ')) =
      ListBlank.mk [] := same
  have impossible : (some Γ'.cons : Option Γ') = none := by
    simpa [trList] using congrArg ListBlank.head marked
  cases impossible

def family : Registration arena (type_of% (@fixed_single_tape)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨fixed_single_tape, rejected, rejected_fails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity arena.Law actual rejected rejected_fails
  dependence := actual_depends

noncomputable def registration :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,0,0,0,0}
      (@fixed_single_tape) (Realization signature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagUniversalSource.fixed_single_tape.__information_unit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagUniversalSource.FullTrack.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ tape => mainTrack tape) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagUniversalSource
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "arg", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end FullTrack

end Reg.D5.S0.Computability.WordNetwork.BiTagUniversalSource
