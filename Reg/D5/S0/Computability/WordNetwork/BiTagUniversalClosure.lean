import D5.S0.Computability.WordNetwork.BiTagUniversalClosure
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S0.Computability.WordNetwork.BiTagUniversalClosure

open Turing
open _root_.D5.S0.Computability.WordNetwork.BiTagUniversalClosure
open _root_.D5.S0.Computability.WordNetwork.BiTagUniversalNumbering (alphabetIndex)
open _root_.D5.S0.Computability.WordNetwork.BiTagUniversalSource (Alphabet)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private abbrev readoutSignature : Signature :=
  signature Unit (fun _ => ListBlank (Fin 1250)) (fun _ => ListBlank Alphabet)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ _ tape => decodeRight tape) (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => decodeRight (ListBlank.mk [0])) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law R := ∀ letters : List (Fin 1250),
    R.readout () () (ListBlank.mk letters) = ListBlank.mk (letters.map alphabetIndex.symm)

private theorem different_heads :
    ListBlank.mk [alphabetIndex.symm 0] ≠ ListBlank.mk [alphabetIndex.symm 1] := by
  intro same
  have equal := congrArg ListBlank.head same
  simp only [ListBlank.head_mk, List.headI_cons] at equal
  have impossible : (0 : Fin 1250) = 1 := alphabetIndex.symm.injective equal
  cases impossible

private theorem rejected : ¬ arena.Law erased := by
  intro law
  have equal := law [1]
  change decodeRight (ListBlank.mk [0]) = ListBlank.mk [alphabetIndex.symm 1] at equal
  rw [decode_right_list] at equal
  exact different_heads equal

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro r
  cases r
  refine ⟨(), ListBlank.mk [0], ListBlank.mk [1], ?_⟩
  change decodeRight (ListBlank.mk [0]) ≠ decodeRight (ListBlank.mk [1])
  rw [decode_right_list, decode_right_list]
  exact different_heads

def family : Registration arena (type_of% @decode_right_list) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@decode_right_list, erased, rejected⟩
  sensitivity := sensitivity arena.Law actual erased rejected
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@decode_right_list) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagUniversalClosure.decode_right_list.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagUniversalClosure.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature (fun _ _ tape => decodeRight tape) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagUniversalClosure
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


namespace Evaluation

open Turing.ToPartrec Turing.PartrecToTM2
open _root_.D5.S0.Computability.WordNetwork
open _root_.D5.S0.Computability.WordNetwork.BiTagUniversalSource (evaluate query mainTrack fixed_single_tape)
open _root_.D5.S0.Computability.WordNetwork.BiTagUniversalNumbering (numberedInput)

private abbrev evalSignature : Signature :=
  signature Code (fun _ => Nat) (fun _ => Part (ListBlank Alphabet))

private def actual : Realization evalSignature :=
  realize evalSignature (fun _ u e => evaluate u e) (fun e => nomatch e)

private def erased : Realization evalSignature :=
  realize evalSignature (fun _ _ _ => Part.none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := evalSignature
  Law R := ∀ (u : Code) (e : Nat),
    let labels := closedLabels u
    letI : Inhabited (Fin labels.states.length) := ⟨labels.numberedStart⟩
    (TM0.eval labels.numberedMachine (numberedInput e)).map decodeRight = R.readout () u e

private theorem rejected : ¬ arena.Law erased := by
  intro law
  obtain ⟨u, _, observations⟩ := fixed_single_tape
  let e := query Nat.Partrec.Code.zero 0
  have gone := (numbered_evaluation u e).symm.trans (law u e)
  change evaluate u e = Part.none at gone
  have observed := observations Nat.Partrec.Code.zero 0
  change (evaluate u e).map mainTrack =
    (fun y => ListBlank.mk ((trList [y]).map some).reverse) <$>
      Nat.Partrec.Code.zero.eval 0 at observed
  rw [gone, Part.map_none] at observed
  change Part.none = Part.some (ListBlank.mk ((trList [0]).map some).reverse) at observed
  exact Part.none_ne_some _ observed

private theorem depends : ObservationalDependence evalSignature actual := by
  intro role
  cases role
  obtain ⟨u, _, observations⟩ := fixed_single_tape
  let e₀ := query Nat.Partrec.Code.zero 0
  let e₁ := query Nat.Partrec.Code.succ 0
  refine ⟨u, e₀, e₁, ?_⟩
  intro same
  change evaluate u e₀ = evaluate u e₁ at same
  have both := congrArg (fun tape : Part (ListBlank Alphabet) => tape.map mainTrack) same
  have zero := observations Nat.Partrec.Code.zero 0
  have one := observations Nat.Partrec.Code.succ 0
  change (evaluate u e₀).map mainTrack =
    Part.some (ListBlank.mk ((trList [0]).map some).reverse) at zero
  change (evaluate u e₁).map mainTrack =
    Part.some (ListBlank.mk ((trList [1]).map some).reverse) at one
  rw [zero, one] at both
  have impossible := congrArg (fun tape : ListBlank (Option Γ') => tape.nth 1)
    (Part.some_injective both)
  change (none : Option Γ') = some Γ'.bit1 at impossible
  cases impossible

def family : Registration arena (type_of% @numbered_evaluation) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@numbered_evaluation, erased, rejected⟩
  sensitivity := sensitivity arena.Law actual erased rejected
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@numbered_evaluation) (Realization evalSignature) Unit Unit where
  unitName := `D5.S0.Computability.WordNetwork.BiTagUniversalClosure.numbered_evaluation.audit
  realizationName := `Reg.D5.S0.Computability.WordNetwork.BiTagUniversalClosure.Evaluation.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize evalSignature (fun _ u e => evaluate u e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.WordNetwork.BiTagUniversalClosure
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Evaluation

end

end Reg.D5.S0.Computability.WordNetwork.BiTagUniversalClosure
