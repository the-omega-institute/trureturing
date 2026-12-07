import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.PrimitiveThroatFibres
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.PrimitiveThroatFibres
open _root_.D5.S3.Observer.Conditioning.PrimitiveThroatFibres
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev componentSignature := SingleDependentReadout.signature Unit (fun _ => ℕ × ℕ) (fun _ => ℚ)
def measured : Realization componentSignature :=
  realize componentSignature (fun _ _ p => fidelity p) (fun e => nomatch e)
def erased : Realization componentSignature :=
  realize componentSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem depends : ObservationalDependence componentSignature measured := by
  intro _
  refine ⟨(),(1,0),(1,1),?_⟩
  change fidelity (1,0) ≠ fidelity (1,1)
  norm_num [fidelity]

abbrev componentArena : Arena where
  signature := componentSignature
  Law observer := ∀ (p q : ℕ × ℕ), p.1.Coprime p.2 → q.1.Coprime q.2 →
    (observer.readout () () p = fidelity q ↔ p = q ∨ p = q.swap)

private theorem erased_fails : ¬ componentArena.Law erased := by
  intro law
  have bad := (law (1,0) (1,0) (by decide) (by decide)).mpr (Or.inl rfl)
  change (0:ℚ) = fidelity (1,0) at bad
  norm_num [fidelity] at bad

def registrationEvidence : Registration componentArena (type_of% (@same_reading_iff)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@same_reading_iff, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity componentArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@same_reading_iff) (Realization componentSignature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.PrimitiveThroatFibres.same_reading_iff.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.PrimitiveThroatFibres.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨componentArena⟩
  objectArena := .source ⟨componentArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source componentArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize componentSignature (fun _ _ p => fidelity p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the unsigned rational throat reading of the first component pair.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.PrimitiveThroatFibres
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","fn","arg","fn","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.PrimitiveThroatFibres
