import LeanInformationAuditInterface.Contract.Registration
import D5.S0.Rewriting.TypedSK
import Reg.Support.DependentFamily

/-! The five laws each observe one application of the checker at a fixed context. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open _root_.D5.S0.Rewriting.TypedSK
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Ty Term

namespace Reg.D5.S0.Rewriting.TypedSK

/-- Vary the checker on the selected term, at a fixed context. -/
abbrev signature : Signature where
  Params := List Ty
  State _ := Term
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := Option Ty
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ Γ t => infer Γ t) (fun e => nomatch e)

def constantAtom : Realization signature :=
  realize signature (fun _ _ _ => some (atom 0)) (fun e => nomatch e)

theorem dependence : ObservationalDependence signature actual := by
  intro i
  exact ⟨[], var 0, closedIdentity, by intro h; cases h⟩

namespace Audit_infer_iff

abbrev arena : Arena where
  signature := signature
  Law F := ∀ (Γ : List Ty) (t : Term) (a : Ty),
    F.readout () Γ t = some a ↔ HasType Γ t a

theorem rejected : ¬ arena.Law constantAtom := by
  intro h
  have ht := (h [] (var 0) (atom 0)).mp rfl
  cases ht with
  | var h => cases h

def registration :
    Registration arena (type_of% (@_root_.D5.S0.Rewriting.TypedSK.infer_iff)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S0.Rewriting.TypedSK.infer_iff, constantAtom, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constantAtom, fun j h => (h (@Subsingleton.elim Unit _ j i)).elim, rfl, rejected⟩
    · intro i
      exact nomatch i
  dependence := dependence

end Audit_infer_iff

noncomputable def registration_infer_iff :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@_root_.D5.S0.Rewriting.TypedSK.infer_iff)
      (type_of% (realize signature (fun _ Γ t => infer Γ t) (fun e => nomatch e)))
      Unit Unit := {
  unitName := `Reg.D5.S0.Rewriting.TypedSK.Audit_infer_iff.unit,
  realizationName := `Reg.D5.S0.Rewriting.TypedSK.Audit_infer_iff.registration,
  realizationSource := none,
  generated := false,
  arena := .source ⟨Audit_infer_iff.arena⟩,
  objectArena := .source ⟨Audit_infer_iff.arena⟩,
  catalog := Lean.Name.anonymous,
  localNames := false,
  realization := .source Audit_infer_iff.arena
    ⟨Audit_infer_iff.registration⟩,
  correspondence := { stage := .evidence, objectStage := .evidence },
  bundleNonempty := .absent,
  readout := some (realize signature (fun _ Γ t => infer Γ t) (fun e => nomatch e)),
  variation := .absent,
  sensitivity := .absent,
  partialSensitivity := none,
  escapeFrom := none,
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSK,
    definition := none, coordinates := #[0],
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "fn", "arg"],
      stateBinder := 0, functionOperand := false,
      stateOperand := some #["arg"], booleanPredicate := false }] },
  continuation := .unknown,
  familyRecord := none,
  options := #[] }

namespace Audit_derives_iff

abbrev arena : Arena where
  signature := signature
  Law F := ∀ (Γ : List Ty) (a : Ty),
    Derives Γ a ↔ ∃ t, F.readout () Γ t = some a

theorem rejected : ¬ arena.Law constantAtom := by
  intro h
  obtain ⟨_, heq⟩ := (h [] _).mp (.k (atom 0) (atom 0))
  cases heq

def registration :
    Registration arena (type_of% (@_root_.D5.S0.Rewriting.TypedSK.derives_iff)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S0.Rewriting.TypedSK.derives_iff, constantAtom, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constantAtom, fun j h => (h (@Subsingleton.elim Unit _ j i)).elim, rfl, rejected⟩
    · intro i
      exact nomatch i
  dependence := dependence

end Audit_derives_iff

noncomputable def registration_derives_iff :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@_root_.D5.S0.Rewriting.TypedSK.derives_iff)
      (type_of% (realize signature (fun _ Γ t => infer Γ t) (fun e => nomatch e)))
      Unit Unit := {
  unitName := `Reg.D5.S0.Rewriting.TypedSK.Audit_derives_iff.unit,
  realizationName := `Reg.D5.S0.Rewriting.TypedSK.Audit_derives_iff.registration,
  realizationSource := none,
  generated := false,
  arena := .source ⟨Audit_derives_iff.arena⟩,
  objectArena := .source ⟨Audit_derives_iff.arena⟩,
  catalog := Lean.Name.anonymous,
  localNames := false,
  realization := .source Audit_derives_iff.arena
    ⟨Audit_derives_iff.registration⟩,
  correspondence := { stage := .evidence, objectStage := .evidence },
  bundleNonempty := .absent,
  readout := some (realize signature (fun _ Γ t => infer Γ t) (fun e => nomatch e)),
  variation := .absent,
  sensitivity := .absent,
  partialSensitivity := none,
  escapeFrom := none,
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSK,
    definition := none, coordinates := #[0],
    readouts := #[{
      path := #["body", "body", "arg", "arg", "body", "fn", "arg"],
      stateBinder := 0, functionOperand := false,
      stateOperand := some #["arg"], booleanPredicate := false }] },
  continuation := .unknown,
  familyRecord := none,
  options := #[] }

namespace Audit_preservation

abbrev arena : Arena where
  signature := signature
  Law F := ∀ (Γ : List Ty) (t u : Term) (a : Ty),
    Step t u → infer Γ t = some a → F.readout () Γ u = some a

theorem rejected : ¬ arena.Law constantAtom := by
  intro h
  let a := arr (atom 0) (atom 0)
  have heq := h [a] (app (app (k a a) (var 0)) (var 0)) (var 0) a .k rfl
  change some (atom 0) = some (arr (atom 0) (atom 0)) at heq
  cases heq

def registration :
    Registration arena (type_of% (@_root_.D5.S0.Rewriting.TypedSK.preservation)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S0.Rewriting.TypedSK.preservation, constantAtom, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constantAtom, fun j h => (h (@Subsingleton.elim Unit _ j i)).elim, rfl, rejected⟩
    · intro i
      exact nomatch i
  dependence := dependence

end Audit_preservation

noncomputable def registration_preservation :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@_root_.D5.S0.Rewriting.TypedSK.preservation)
      (type_of% (realize signature (fun _ Γ t => infer Γ t) (fun e => nomatch e)))
      Unit Unit := {
  unitName := `Reg.D5.S0.Rewriting.TypedSK.Audit_preservation.unit,
  realizationName := `Reg.D5.S0.Rewriting.TypedSK.Audit_preservation.registration,
  realizationSource := none,
  generated := false,
  arena := .source ⟨Audit_preservation.arena⟩,
  objectArena := .source ⟨Audit_preservation.arena⟩,
  catalog := Lean.Name.anonymous,
  localNames := false,
  realization := .source Audit_preservation.arena
    ⟨Audit_preservation.registration⟩,
  correspondence := { stage := .evidence, objectStage := .evidence },
  bundleNonempty := .absent,
  readout := some (realize signature (fun _ Γ t => infer Γ t) (fun e => nomatch e)),
  variation := .absent,
  sensitivity := .absent,
  partialSensitivity := none,
  escapeFrom := none,
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSK,
    definition := none, coordinates := #[0],
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg"],
      stateBinder := 0, functionOperand := false,
      stateOperand := some #["arg"], booleanPredicate := false }] },
  continuation := .unknown,
  familyRecord := none,
  options := #[] }

namespace Audit_same_type_application

abbrev arena : Arena where
  signature := signature
  Law F := ∀ (Γ : List Ty) (f x : Term),
    F.readout () Γ f = infer Γ x → infer Γ (app f x) = none

theorem rejected : ¬ arena.Law constantAtom := by
  intro h
  have heq := h [arr (atom 0) (atom 0), atom 0] (var 0) (var 1) rfl
  cases heq

def registration :
    Registration arena (type_of% (@_root_.D5.S0.Rewriting.TypedSK.same_type_application)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S0.Rewriting.TypedSK.same_type_application, constantAtom, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constantAtom, fun j h => (h (@Subsingleton.elim Unit _ j i)).elim, rfl, rejected⟩
    · intro i
      exact nomatch i
  dependence := dependence

end Audit_same_type_application

noncomputable def registration_same_type_application :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@_root_.D5.S0.Rewriting.TypedSK.same_type_application)
      (type_of% (realize signature (fun _ Γ t => infer Γ t) (fun e => nomatch e)))
      Unit Unit := {
  unitName := `Reg.D5.S0.Rewriting.TypedSK.Audit_same_type_application.unit,
  realizationName := `Reg.D5.S0.Rewriting.TypedSK.Audit_same_type_application.registration,
  realizationSource := none,
  generated := false,
  arena := .source ⟨Audit_same_type_application.arena⟩,
  objectArena := .source ⟨Audit_same_type_application.arena⟩,
  catalog := Lean.Name.anonymous,
  localNames := false,
  realization := .source Audit_same_type_application.arena
    ⟨Audit_same_type_application.registration⟩,
  correspondence := { stage := .evidence, objectStage := .evidence },
  bundleNonempty := .absent,
  readout := some (realize signature (fun _ Γ t => infer Γ t) (fun e => nomatch e)),
  variation := .absent,
  sensitivity := .absent,
  partialSensitivity := none,
  escapeFrom := none,
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSK,
    definition := none, coordinates := #[0],
    readouts := #[{
      path := #["body", "body", "body", "domain", "fn", "arg"],
      stateBinder := 0, functionOperand := false,
      stateOperand := some #["arg"], booleanPredicate := false }] },
  continuation := .unknown,
  familyRecord := none,
  options := #[] }

namespace Audit_erasure_boundary

abbrev arena.{w} : Arena where
  signature := signature
  Law F := ∀ (Γ : List Ty) (a : Ty),
    F.readout () Γ (identity a) = some (arr a a) ∧
    ∃ u v, (∀ (O : Sort w) (observe : Raw → O),
        observe (erase u) = observe (erase (identity a)) ∧
        observe (erase v) = observe (erase (identity a))) ∧
      infer Γ u = some (arr (arr a a) (arr a a)) ∧ arr a a ≠ arr (arr a a) (arr a a) ∧
      infer Γ v = none

theorem rejected.{w} : ¬ arena.{w}.Law constantAtom := by
  intro h
  have heq := (h [] (atom 0)).1
  cases heq

def registration.{w} :
    Registration arena.{w} (type_of% (@_root_.D5.S0.Rewriting.TypedSK.erasure_boundary.{w})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.D5.S0.Rewriting.TypedSK.erasure_boundary.{w}, constantAtom, rejected⟩
  sensitivity := by
    constructor
    · intro i
      exact ⟨constantAtom, fun j h => (h (@Subsingleton.elim Unit _ j i)).elim, rfl, rejected⟩
    · intro i
      exact nomatch i
  dependence := dependence

end Audit_erasure_boundary

noncomputable def registration_erasure_boundary.{w} :
    LeanInformationAudit.Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
      (@_root_.D5.S0.Rewriting.TypedSK.erasure_boundary.{w})
      (type_of% (realize signature (fun _ Γ t => infer Γ t) (fun e => nomatch e)))
      Unit Unit := {
  unitName := `Reg.D5.S0.Rewriting.TypedSK.Audit_erasure_boundary.unit,
  realizationName := `Reg.D5.S0.Rewriting.TypedSK.Audit_erasure_boundary.registration,
  realizationSource := none,
  generated := false,
  arena := .source ⟨Audit_erasure_boundary.arena.{w}⟩,
  objectArena := .source ⟨Audit_erasure_boundary.arena.{w}⟩,
  catalog := Lean.Name.anonymous,
  localNames := false,
  realization := .source Audit_erasure_boundary.arena.{w}
    ⟨Audit_erasure_boundary.registration.{w}⟩,
  correspondence := { stage := .evidence, objectStage := .evidence },
  bundleNonempty := .absent,
  readout := some (realize signature (fun _ Γ t => infer Γ t) (fun e => nomatch e)),
  variation := .absent,
  sensitivity := .absent,
  partialSensitivity := none,
  escapeFrom := none,
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSK,
    definition := none, coordinates := #[0],
    readouts := #[{
      path := #["body", "body", "fn", "arg", "fn", "arg"],
      stateBinder := 0, functionOperand := false,
      stateOperand := some #["arg"], booleanPredicate := false }] },
  continuation := .unknown,
  familyRecord := none,
  options := #[] }

end Reg.D5.S0.Rewriting.TypedSK
