import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.BilateralOddRectangles
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.BilateralOddRectangles
open _root_.D5.S3.Observer.Conditioning.BilateralOddRectangles
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev cubeSignature := SingleDependentReadout.signature ℕ Mask (fun _ => ℕ)
def measured : Realization cubeSignature :=
  realize cubeSignature (fun _ _ p => retained p) (fun e => nomatch e)
def erased : Realization cubeSignature :=
  realize cubeSignature (fun _ _ _ => 2) (fun e => nomatch e)

private theorem depends : ObservationalDependence cubeSignature measured := by
  intro _
  refine ⟨0,(fun _=>∅),(fun _=>Finset.univ),?_⟩
  change retained (n:=0) (fun _=>∅)≠retained (n:=0) (fun _=>Finset.univ)
  simp [retained]

abbrev cubeArena : Arena where
  signature := cubeSignature
  Law observer := ∀ {n : ℕ} (M : Mask n),
    (Fintype.card (Word n)*Fintype.card (Word n)+Fintype.card (Word n)<2*observer.readout () n M →
      Primitive M) ∧ ∃ Z : Mask n, ¬Primitive Z ∧
        2*retained Z=Fintype.card (Word n)*Fintype.card (Word n)+Fintype.card (Word n)

private theorem erased_fails : ¬cubeArena.Law erased := by
  intro law
  have bad := (law (n:=0) (fun _=>∅)).1 (by
    change Fintype.card (Word 0)*Fintype.card (Word 0)+Fintype.card (Word 0)<2*2
    simp)
  obtain ⟨_,_,i,_⟩ := bad
  exact Fin.elim0 i

def registrationEvidence : Registration cubeArena (type_of% (@sharp_odd_rectangle_threshold)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@sharp_odd_rectangle_threshold, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity cubeArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@sharp_odd_rectangle_threshold) (Realization cubeSignature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.BilateralOddRectangles.sharp_odd_rectangle_threshold.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.BilateralOddRectangles.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨cubeArena⟩
  objectArena := .source ⟨cubeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source cubeArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize cubeSignature (fun _ _ p => retained p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the number of retained ports in the supplied bilateral mask.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.BilateralOddRectangles
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","fn","arg","domain","arg","arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.BilateralOddRectangles
