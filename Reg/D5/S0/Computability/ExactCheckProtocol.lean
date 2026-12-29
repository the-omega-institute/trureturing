import D5.S0.Computability.ExactCheckProtocol
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observe the decoded schedules and the compatibility of two rows. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.Computability.ExactCheckProtocol

open _root_.D5.S0.Computability.ExactCheckProtocol
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

/-- Replacing every symbol by S00 makes both parties send in every round. -/
private def erased (ι : Type) (d : ℕ) : ι → Row d := fun _ _ => 0

/-- One label, with Alice sending zero to Bob. -/
private def listening : Unit → Row 1 := fun _ _ => 4

private theorem different : decoded listening ≠ decoded (erased Unit 1) := by
  intro h
  have clash : Action.listen false = Action.send false :=
    congrArg (fun p : Protocol Unit 1 => p.bob () 0) h
  cases clash

namespace CompatibleRows

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature (Σ _ : Type, ℕ)
    (fun p => p.1 → Row p.2) (fun p => Protocol p.1 p.2)

private def actual : Realization signature :=
  realize signature (fun _ _ w => decoded w) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ p _ => decoded (erased p.1 p.2)) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {ι : Type} {d : ℕ} (p : Protocol ι d),
    Valid p ↔ ∃ w : ι → Row d,
      R.readout () ⟨ι, d⟩ w = p ∧ Function.Injective w ∧ Family w

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have valid : Valid (decoded listening) := by
    apply (valid_iff_compatible_rows _).mpr
    exact ⟨listening, rfl, by intro i j _; exact Subsingleton.elim i j,
      fun i j ne => (ne (Subsingleton.elim i j)).elim⟩
  obtain ⟨_, he, _, _⟩ := (h (decoded listening)).mp valid
  exact different he.symm

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  exact ⟨⟨Unit, 1⟩, listening, erased Unit 1, different⟩

def sourceRegistration : Registration arena (type_of% @valid_iff_compatible_rows) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@valid_iff_compatible_rows, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@valid_iff_compatible_rows) (Realization signature) Unit Unit where
  unitName := .str ``valid_iff_compatible_rows "__information_unit"
  realizationName := ``sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ w => decoded w) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.ExactCheckProtocol
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end CompatibleRows

namespace Separation

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature
    (Σ d : ℕ, Row d)
    (fun p => Row p.1)
    (fun p => Row p.1)

private def actual : Realization signature :=
  realize signature
    (fun _ _ v => v)
    (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature
    (fun _ p _ => p.2)
    (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ {d : ℕ} {u v : Row d},
    Compatible u v → u ≠ R.readout () ⟨d, u⟩ v

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hc : Compatible (d := 1)
      (fun _ => 4) (fun _ => 5) := by
    decide
  have bad : (fun _ => 4 : Row 1) ≠
      (fun _ => 4 : Row 1) :=
    @h 1 (fun _ => 4) (fun _ => 5) hc
  exact bad rfl

private theorem dependence :
    ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨1, fun _ => 4⟩,
    (fun _ => 4), (fun _ => 5), ?_⟩
  change (fun _ => 4 : Row 1) ≠
    (fun _ => 5 : Row 1)
  intro he
  have clash : (4 : Fin 8) = 5 :=
    congrFun he 0
  exact (by decide : (4 : Fin 8) ≠ 5) clash

def sourceRegistration :
    Registration arena (type_of% @compatible_ne) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@compatible_ne, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@compatible_ne) (Realization signature) Unit Unit where
  unitName := .str ``compatible_ne "__information_unit"
  realizationName := ``sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some
    (realize signature
      (fun _ _ v => v)
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.ExactCheckProtocol
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Separation

end Reg.D5.S0.Computability.ExactCheckProtocol
