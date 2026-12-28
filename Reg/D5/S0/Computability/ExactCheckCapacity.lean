import D5.S0.Computability.ExactCheckCapacity
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout

/-! Observe the threshold on the finite label count in the equivalence. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace Reg.D5.S0.Computability.ExactCheckCapacity

open _root_.D5.S0.Computability.ExactCheckProtocol
open _root_.D5.S0.Computability.ExactCheckCapacity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

private abbrev signature : Signature :=
  _root_.Reg.Support.UniverseSingleReadout.signature (Σ ι : Type, Fintype ι)
    (fun _ => ℕ) (fun _ => Bool)

private def actual : Realization signature :=
  realize signature (fun _ _ n => decide (n ≤ 10)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => true) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law R := ∀ (ι : Type) [inst : Fintype ι],
    (∃ p : Protocol ι 3, Valid p) ↔ R.readout () ⟨ι, inst⟩ (Fintype.card ι) = true

private theorem source_iff : (type_of% @capacity) ↔ arena.Law actual := by
  simp [actual, realize]

/-- A constant positive threshold would produce an eleven-label protocol. -/
private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have bad : Fintype.card (Fin 11) ≤ 10 :=
    (capacity (Fin 11)).mp ((h (Fin 11)).mpr rfl)
  rw [Fintype.card_fin] at bad
  exact (by decide : ¬ (11 : ℕ) ≤ 10) bad

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨Fin 11, inferInstance⟩, 10, 11, ?_⟩
  change true ≠ false
  decide

def sourceRegistration : Registration arena (type_of% @capacity) where
  actual := actual
  bridge := source_iff
  variation := ⟨source_iff.mp (@capacity), rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.UniverseSingleReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := dependence

def registration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@capacity) (Realization signature) Unit Unit where
  unitName := .str ``capacity "__information_unit"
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
    (realize signature (fun _ _ n => decide (n ≤ 10))
      (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S0.Computability.ExactCheckCapacity
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S0.Computability.ExactCheckCapacity
