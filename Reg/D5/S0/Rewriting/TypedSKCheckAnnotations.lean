import D5.S0.Rewriting.TypedSKCheckAnnotations
import Reg.D5.S0.Rewriting.TypedSKCheckRouting
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false

namespace Reg.D5.S0.Rewriting.TypedSKCheckMachine

open _root_.Complexity
open _root_.D5.S0.Rewriting.TypedSK (Ty)
open _root_.D5.S0.Rewriting.TypedSKCheckMachine
open _root_.D5.S0.Rewriting.TypedSKStackCompile (typePrefix)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

namespace KWalk

private abbrev readoutSignature : Signature :=
  signature Ty
    (fun _ => Ty) (fun _ => Nat)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p ty => kCost p ty) (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (a b : Ty) (input context types : List Bool),
    ∃ steps, steps ≤ O.readout () a b ∧ Walk (phaseEntry .k)
      (frame input context (typePrefix b ++ (typePrefix a ++ types))) steps
      (phaseEntry .header) (frame input context (typePrefix (.arr a (.arr b a)) ++ types))

private theorem replacement_fails : ¬ arena.Law erased := by
  intro law
  obtain ⟨steps, bound, path⟩ := law (.atom 0) (.atom 0) [] [] []
  change steps ≤ 0 at bound
  have zero := Nat.eq_zero_of_le_zero bound
  subst steps
  exact (by decide +kernel : phaseEntry .k ≠ phaseEntry .header) (zeroLabel path)

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨(.atom 0), .atom 0, .atom 1, ?_⟩
  change kCost (.atom 0) (.atom 0) ≠ kCost (.atom 0) (.atom 1)
  decide +kernel

def family : Registration arena (type_of% @k_walk) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@k_walk, erased, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual erased replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@k_walk) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKCheckMachine.k_walk.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKCheckMachine.KWalk.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature
    (fun _ p ty => kCost p ty) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKCheckAnnotations
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end KWalk

namespace SWalk

private abbrev readoutSignature : Signature :=
  signature (Σ _ : Ty, Ty)
    (fun _ => Ty) (fun _ => Nat)

private def actual : Realization readoutSignature :=
  realize readoutSignature (fun _ p ty => sCost p.1 p.2 ty) (fun e => nomatch e)

private def erased : Realization readoutSignature :=
  realize readoutSignature (fun _ _ _ => 0) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := readoutSignature
  Law O := ∀ (a b c : Ty) (input context types : List Bool),
    ∃ steps, steps ≤ O.readout () ⟨a, b⟩ c ∧ Walk (phaseEntry .s)
      (frame input context (typePrefix c ++ (typePrefix b ++ (typePrefix a ++ types)))) steps
      (phaseEntry .header) (frame input context (typePrefix (.arr (.arr a (.arr b c)) (.arr (.arr a b) (.arr a c))) ++ types))

private theorem replacement_fails : ¬ arena.Law erased := by
  intro law
  obtain ⟨steps, bound, path⟩ := law (.atom 0) (.atom 0) (.atom 0) [] [] []
  change steps ≤ 0 at bound
  have zero := Nat.eq_zero_of_le_zero bound
  subst steps
  exact (by decide +kernel : phaseEntry .s ≠ phaseEntry .header) (zeroLabel path)

private theorem depends : ObservationalDependence readoutSignature actual := by
  intro role
  cases role
  refine ⟨⟨.atom 0, .atom 0⟩, .atom 0, .atom 1, ?_⟩
  change sCost (.atom 0) (.atom 0) (.atom 0) ≠ sCost (.atom 0) (.atom 0) (.atom 1)
  decide +kernel

def family : Registration arena (type_of% @s_walk) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@s_walk, erased, replacement_fails⟩
  sensitivity := sensitivity arena.Law actual erased replacement_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@s_walk) (Realization readoutSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKCheckMachine.s_walk.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKCheckMachine.SWalk.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize readoutSignature
    (fun _ p ty => sCost p.1 p.2 ty) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKCheckAnnotations
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "arg", "body", "fn", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end SWalk

end
end Reg.D5.S0.Rewriting.TypedSKCheckMachine
