import D5.S0.Rewriting.TypedSKProofWire
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.Rewriting.TypedSKProofWire

open _root_.D5.S0.Rewriting.TypedSK (Ty Term)
open _root_.D5.S0.Rewriting.TypedSKProofAcceptance (Evidence)
open _root_.D5.S0.Rewriting.TypedSKProofWire
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private abbrev sig : Signature :=
  signature (Σ _ : List Ty, Ty) (fun _ => Nat) (fun _ => Option (Term × Evidence))

private def actual : Realization sig :=
  realize sig (fun _ request code => decode request.1 request.2 code) (fun e => nomatch e)

private def erased : Realization sig :=
  realize sig (fun _ _ _ => none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := sig
  Law O := ∀ (Γ : List Ty) (a : Ty) (code : Nat) (t : Term) (e : Evidence),
    O.readout () ⟨Γ, a⟩ code = some (t, e) ↔ code = encode Γ a t e

private theorem erased_fails : ¬ arena.Law erased := by
  intro law
  let e : Evidence := ⟨0, 0, .var 0⟩
  have bad := (law [] (.atom 0) (encode [] (.atom 0) (.var 0) e) (.var 0) e).mpr rfl
  change none = some ((.var 0, e) : Term × Evidence) at bad
  cases bad

private theorem actual_depends : ObservationalDependence sig actual := by
  intro role
  cases role
  let e : Evidence := ⟨0, 0, .var 0⟩
  refine ⟨⟨[], .atom 0⟩, encode [] (.atom 0) (.var 0) e, encode [] (.atom 0) (.var 1) e, ?_⟩
  simp only [actual, realize]
  rw [(decode_exact _ _ _ _ _).mpr rfl, (decode_exact _ _ _ _ _).mpr rfl]
  intro h
  have wrong : ((.var 0, e) : Term × Evidence) = (.var 1, e) := Option.some.inj h
  have index := Term.var.inj (congrArg Prod.fst wrong)
  cases index

def family : Registration arena (type_of% @decode_exact) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@decode_exact, erased, erased_fails⟩
  sensitivity := sensitivity arena.Law actual erased erased_fails
  dependence := actual_depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@decode_exact) (Realization sig) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKProofWire.decode_exact.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKProofWire.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ request code => decode request.1 request.2 code)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKProofWire
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S0.Rewriting.TypedSKProofWire
