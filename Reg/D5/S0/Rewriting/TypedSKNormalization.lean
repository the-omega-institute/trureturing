import D5.S0.Rewriting.TypedSKNormalization
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.Rewriting.TypedSKNormalization

open _root_.D5.S0.Rewriting.TypedSK
open _root_.D5.S0.Rewriting.TypedSK.Normalization
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit
open Ty Term

noncomputable section

private abbrev stepSignature : Signature :=
  signature Unit (fun _ => Term) (fun _ => Option Term)

private def actual : Realization stepSignature :=
  realize stepSignature (fun _ _ t => step? t) (fun e => nomatch e)

private def replacement : Realization stepSignature :=
  realize stepSignature (fun _ _ _ => some (var 0)) (fun e => nomatch e)

private theorem depends : ObservationalDependence stepSignature actual := by
  intro role
  cases role
  exact ⟨(), var 0, app (app (k (atom 0) (atom 0)) (var 0)) (var 0),
    by intro bad; cases bad⟩

namespace Sound

private abbrev arena : Arena where
  signature := stepSignature
  Law O := ∀ t u : Term, O.readout () () t = some u → Step t u

private theorem rejected : ¬ arena.Law replacement := by
  intro law
  cases law (var 0) (var 0) rfl

def family : Registration arena (type_of% @step_sound) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@step_sound, replacement, rejected⟩
  sensitivity := sensitivity arena.Law actual replacement rejected
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@step_sound) (Realization stepSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSK.Normalization.step_sound.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKNormalization.Sound.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize stepSignature (fun _ _ t => step? t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKNormalization
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "domain", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Sound

namespace Normal

private abbrev arena : Arena where
  signature := stepSignature
  Law O := ∀ t : Term, O.readout () () t = none ↔ ∀ u, ¬ Step t u

private theorem rejected : ¬ arena.Law replacement := by
  intro law
  have bad := (law (var 0)).mpr (by intro u h; cases h)
  cases bad

def family : Registration arena (type_of% @step_none_iff) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@step_none_iff, replacement, rejected⟩
  sensitivity := sensitivity arena.Law actual replacement rejected
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@step_none_iff) (Realization stepSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSK.Normalization.step_none_iff.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKNormalization.Normal.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize stepSignature (fun _ _ t => step? t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKNormalization
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Normal

namespace Typed

private abbrev arena : Arena where
  signature := stepSignature
  Law O := ∀ (Γ : List Ty) (t u : Term) (a : Ty),
    O.readout () () t = some u → HasType Γ t a → HasType Γ u a

private theorem rejected : ¬ arena.Law replacement := by
  intro law
  have typed : HasType [] closedIdentity (arr (atom 0) (atom 0)) :=
    (infer_iff [] closedIdentity _).mp rfl
  have bad := law [] closedIdentity (var 0) _ rfl typed
  cases bad with
  | var h => cases h

def family : Registration arena (type_of% @step_preserves) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@step_preserves, replacement, rejected⟩
  sensitivity := sensitivity arena.Law actual replacement rejected
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@step_preserves) (Realization stepSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSK.Normalization.step_preserves.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKNormalization.Typed.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize stepSignature (fun _ _ t => step? t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKNormalization
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Typed

namespace Termination

private abbrev runSignature : Signature :=
  signature Nat (fun _ => Term) (fun _ => Option Term)

private def actual : Realization runSignature :=
  realize runSignature (fun _ n t => advance n t) (fun e => nomatch e)

private def replacement : Realization runSignature :=
  realize runSignature (fun _ _ _ => none) (fun e => nomatch e)

private theorem depends : ObservationalDependence runSignature actual := by
  intro role
  cases role
  exact ⟨0, var 0, var 1, by intro bad; cases bad⟩

private abbrev arena : Arena where
  signature := runSignature
  Law O := ∀ (Γ : List Ty) (t : Term) (a : Ty), HasType Γ t a →
    ∃ n u, O.readout () n t = some u ∧ step? u = none ∧ HasType Γ u a

private theorem rejected : ¬ arena.Law replacement := by
  intro law
  obtain ⟨n, u, h, _⟩ := law [atom 0] (var 0) (atom 0) (.var rfl)
  cases h

def family : Registration arena (type_of% @terminates) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@terminates, replacement, rejected⟩
  sensitivity := sensitivity arena.Law actual replacement rejected
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@terminates) (Realization runSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSK.Normalization.terminates.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKNormalization.Termination.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize runSignature (fun _ n t => advance n t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKNormalization
    definition := none
    coordinates := #[4]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body",
        "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Termination

end
end Reg.D5.S0.Rewriting.TypedSKNormalization
