import D5.S0.Rewriting.TypedSKProofSearch
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.DependentFamily

set_option autoImplicit false
set_option relaxedAutoImplicit false

open _root_.D5.S0.Rewriting.TypedSK
open _root_.D5.S0.Rewriting.TypedSKProofSearch
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Ty

namespace Reg.D5.S0.Rewriting.TypedSKProofSearch

private abbrev signature : Signature where
  Params := List Ty
  State _ := Ty
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Bool
  Anchor := Empty
  finiteAnchor := inferInstance

private def actual : Realization signature :=
  realize signature (fun _ Γ a => search Γ a) (fun e => nomatch e)

private def rejectAll : Realization signature :=
  realize signature (fun _ _ _ => false) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law F := ∀ (Γ : List Ty) (a : Ty), F.readout () Γ a = true ↔ Derives Γ a

private def a : Ty := atom 0

private theorem rejected : ¬ arena.Law rejectAll := by
  intro h
  have d : Derives [] (arr a a) :=
    (derives_iff [] (arr a a)).mpr ⟨identity a, rfl⟩
  have e := (h [] (arr a a)).mpr d
  change false = true at e
  cases e

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  refine ⟨[], a, arr a a, ?_⟩
  intro same
  change search [] a = search [] (arr a a) at same
  have no : search [] a = false := by decide
  have yes : search [] (arr a a) = true := by decide
  rw [no, yes] at same
  cases same

def registration :
    Registration arena (type_of% (@_root_.D5.S0.Rewriting.TypedSKProofSearch.search_iff_derives)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S0.Rewriting.TypedSKProofSearch.search_iff_derives, rejectAll, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨rejectAll, fun j h => (h (@Subsingleton.elim Unit _ j i)).elim, rfl, rejected⟩
    · intro i
      exact nomatch i
  dependence := dependence

noncomputable def audit :
    Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@_root_.D5.S0.Rewriting.TypedSKProofSearch.search_iff_derives)
      (type_of% (realize signature (fun _ Γ a => search Γ a) (fun e => nomatch e)))
      Unit Unit := {
  unitName := `Reg.D5.S0.Rewriting.TypedSKProofSearch.unit,
  realizationName := `Reg.D5.S0.Rewriting.TypedSKProofSearch.registration,
  realizationSource := none,
  generated := false,
  arena := .source ⟨arena⟩,
  objectArena := .source ⟨arena⟩,
  catalog := Lean.Name.anonymous,
  localNames := false,
  realization := .source arena ⟨registration⟩,
  correspondence := { stage := .evidence, objectStage := .evidence },
  bundleNonempty := .absent,
  readout := some (realize signature (fun _ Γ a => search Γ a) (fun e => nomatch e)),
  variation := .absent,
  sensitivity := .absent,
  partialSensitivity := none,
  escapeFrom := none,
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKProofSearch,
    definition := none, coordinates := #[0],
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg"],
      stateBinder := 0, functionOperand := false,
      stateOperand := some #["arg"], booleanPredicate := false }] },
  continuation := .unknown,
  familyRecord := none,
  options := #[] }

end Reg.D5.S0.Rewriting.TypedSKProofSearch
