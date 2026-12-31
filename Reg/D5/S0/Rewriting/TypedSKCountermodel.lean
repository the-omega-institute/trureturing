import D5.S0.Rewriting.TypedSKCountermodel
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Observe the independent check and the negative-certificate generator. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.Rewriting.TypedSKCountermodel

open _root_.D5.S0.Rewriting.TypedSK (Ty Derives identity derives_iff)
open _root_.D5.S0.Rewriting.TypedSKCountermodel
open _root_.D5.S0.Rewriting.TypedSKProofSearch (formulas search)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support.SingleDependentReadout (signature sensitivity)
open LeanInformationAudit

noncomputable section

private def a : Ty := .atom 0
private def identityGoal : Ty := .arr a a
private def falseAtom : Model := ⟨1, 0, [(0, 0)], []⟩
private def trueAtom : Model := ⟨1, 0, [(0, 0)], [(0, 0)]⟩

private theorem derives_identity : Derives [] identityGoal :=
  (derives_iff [] identityGoal).mpr ⟨identity a, rfl⟩

private theorem found_identity : search [] identityGoal = true := by decide
private theorem no_atom : search [] a = false := by decide

private abbrev checkSignature : Signature :=
  signature (Σ _ : List Ty, Ty) (fun _ => Model) (fun _ => Except Failure Unit)

private def checkActual : Realization checkSignature :=
  realize checkSignature (fun _ p m => check p.1 p.2 m) (fun e => nomatch e)

private theorem checkDepends : ObservationalDependence checkSignature checkActual := by
  intro role
  cases role
  refine ⟨⟨[], a⟩, falseAtom, trueAtom, ?_⟩
  intro same
  have yes : check [] a falseAtom = .ok () := rfl
  have no : check [] a trueAtom = .error .goal := rfl
  have impossible := yes.symm.trans (same.trans no)
  cases impossible

private abbrev extractSignature : Signature :=
  signature (List Ty) (fun _ => Ty) (fun _ => Option Model)

private def extractActual : Realization extractSignature :=
  realize extractSignature (fun _ Γ a => extract Γ a) (fun e => nomatch e)

private theorem extractDepends : ObservationalDependence extractSignature extractActual := by
  intro role
  cases role
  refine ⟨[], a, identityGoal, ?_⟩
  intro same
  obtain ⟨m, found⟩ := (extract_iff_search [] a).mpr no_atom
  have wrong := (extract_iff_search [] identityGoal).mp ⟨m, same.symm.trans found⟩
  rw [found_identity] at wrong
  cases wrong

namespace Sound

private def replacement : Realization checkSignature :=
  realize checkSignature (fun _ _ _ => .ok ()) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := checkSignature
  Law O := ∀ (Γ : List Ty) (a : Ty) (m : Model),
    O.readout () ⟨Γ, a⟩ m = .ok () → ¬ Derives Γ a

private theorem replacement_fails : ¬ arena.Law replacement := by
  intro law
  exact law [] identityGoal falseAtom rfl derives_identity

def family : Registration arena (type_of% @check_sound) where
  actual := checkActual
  bridge := Iff.rfl
  variation := ⟨@check_sound, replacement, replacement_fails⟩
  sensitivity := sensitivity arena.Law checkActual replacement replacement_fails
  dependence := checkDepends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@check_sound) (Realization checkSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKCountermodel.check_sound.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKCountermodel.Sound.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize checkSignature (fun _ p m => check p.1 p.2 m) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKCountermodel
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Sound

namespace Validity

private def replacement : Realization extractSignature :=
  realize extractSignature (fun _ _ _ => some falseAtom) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := extractSignature
  Law O := ∀ (Γ : List Ty) (a : Ty) (m : Model),
    O.readout () Γ a = some m →
      check Γ a m = .ok () ∧
        -- Use the Nat power instance elaborated in the D5 statement.
        m.size ≤ @HPow.hPow Nat Nat Nat (@instHPow Nat Nat (@instPowNat Nat instNatPowNat))
          2 (formulas Γ a).length

private theorem replacement_fails : ¬ arena.Law replacement := by
  intro law
  have checked := (law [] identityGoal falseAtom rfl).1
  have rejected : check [] identityGoal falseAtom = .error .goal := rfl
  rw [rejected] at checked
  cases checked

def family : Registration arena (type_of% @extract_valid) where
  actual := extractActual
  bridge := Iff.rfl
  variation := ⟨@extract_valid, replacement, replacement_fails⟩
  sensitivity := sensitivity arena.Law extractActual replacement replacement_fails
  dependence := extractDepends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@extract_valid) (Realization extractSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKCountermodel.extract_valid.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKCountermodel.Validity.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize extractSignature (fun _ Γ a => extract Γ a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKCountermodel
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "domain", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Validity

namespace Search

private def replacement : Realization extractSignature :=
  realize extractSignature (fun _ _ _ => none) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := extractSignature
  Law O := ∀ (Γ : List Ty) (a : Ty),
    (∃ m, O.readout () Γ a = some m) ↔ search Γ a = false

private theorem replacement_fails : ¬ arena.Law replacement := by
  intro law
  obtain ⟨_, found⟩ := (law [] a).mpr no_atom
  cases found

def family : Registration arena (type_of% @extract_iff_search) where
  actual := extractActual
  bridge := Iff.rfl
  variation := ⟨@extract_iff_search, replacement, replacement_fails⟩
  sensitivity := sensitivity arena.Law extractActual replacement replacement_fails
  dependence := extractDepends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@extract_iff_search) (Realization extractSignature) Unit Unit where
  unitName := `D5.S0.Rewriting.TypedSKCountermodel.extract_iff_search.audit
  realizationName := `Reg.D5.S0.Rewriting.TypedSKCountermodel.Search.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := .anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize extractSignature (fun _ Γ a => extract Γ a) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Rewriting.TypedSKCountermodel
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Search

end
end Reg.D5.S0.Rewriting.TypedSKCountermodel
