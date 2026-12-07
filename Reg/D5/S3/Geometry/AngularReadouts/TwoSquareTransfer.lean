import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.AngularReadouts.TwoSquareTransfer
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic.LinearCombination

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Geometry.AngularReadouts.TwoSquareTransfer
open _root_.D5.S3.Geometry.AngularReadouts.TwoSquareTransfer
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

private abbrev Word := Fin 4 → ℚ
private def PolynomialLaw (T : Address → Address → ℚ) : Prop :=
  ∃ a b c d : ℚ, a*d ≠ b*c ∧ ∀ i j,
    T i j = a+b*angle j+c*angle i+d*angle i*angle j

private theorem zero_rejected : ¬ PolynomialLaw (fun _ _ => 0) := by
  rintro ⟨a,b,c,d,h,entries⟩
  have hd : angle 63 ≠ angle 60 := by decide +kernel
  have pos := mul_ne_zero (sub_ne_zero.mpr h) (pow_ne_zero 2 (sub_ne_zero.mpr hd))
  apply pos
  have eqn :
      (a+b*angle 63+c*angle 63+d*angle 63*angle 63) *
      (a+b*angle 60+c*angle 60+d*angle 60*angle 60) -
      (a+b*angle 60+c*angle 63+d*angle 63*angle 60) *
      (a+b*angle 63+c*angle 60+d*angle 60*angle 63) = 0 := by
    rw [← entries 63 63, ← entries 60 60, ← entries 63 60, ← entries 60 63]
    ring
  linear_combination eqn

private theorem changes : ∃ i j k : Address, transfer left right i j ≠ transfer left right i k := by
  by_contra! h
  exact raw_factor_and_minor.2 (by rw [h 63 63 60, h 60 60 63])

abbrev wordSignature := SingleDependentReadout.signature Unit (fun _ => Word) (fun _ => Bool)

def wordActual : Realization wordSignature :=
  realize wordSignature (fun _ _ w => accepts w right) (fun e => nomatch e)
def wordErased : Realization wordSignature :=
  realize wordSignature (fun _ _ _ => false) (fun e => nomatch e)

abbrev wordArena : Arena where
  signature := wordSignature
  Law obs := obs.readout () () left = true

private theorem wordRejected : ¬ wordArena.Law wordErased := by decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 6000000 in
private theorem wordDepends : ObservationalDependence wordSignature wordActual := by
  intro _
  refine ⟨(), left, (fun _ => 1), ?_⟩
  change accepts left right ≠ accepts (fun _ => 1) right
  rw [weights_accepted]
  decide +kernel

def wordEvidence : Registration wordArena (type_of% (@weights_accepted)) where
  actual := wordActual
  bridge := Iff.rfl
  variation := ⟨@weights_accepted, wordErased, wordRejected⟩
  sensitivity := SingleDependentReadout.sensitivity _ _ _ wordRejected
  dependence := wordDepends

def wordAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weights_accepted) (Realization wordSignature) Unit Unit where
  unitName := `D5.S3.Geometry.AngularReadouts.TwoSquareTransfer.weights_accepted.audit
  realizationName := `Reg.D5.S3.Geometry.AngularReadouts.TwoSquareTransfer.wordEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨wordArena⟩
  objectArena := .source ⟨wordArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source wordArena ⟨wordEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize wordSignature (fun _ _ w => accepts w right) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.AngularReadouts.TwoSquareTransfer
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["fn", "arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev checkerSignature := SingleDependentReadout.signature (Word × Word × Address) (fun _ => Address) (fun _ => ℚ)

def checkerActual : Realization checkerSignature :=
  realize checkerSignature (fun _ p j => transfer p.1 p.2.1 p.2.2 j) (fun e => nomatch e)
def checkerErased : Realization checkerSignature :=
  realize checkerSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev checkerArena : Arena where
  signature := checkerSignature
  Law obs := ∀ l r, accepts l r = true → PolynomialLaw (fun i j => obs.readout () (l,r,i) j)

private theorem checkerRejected : ¬ checkerArena.Law checkerErased := by
  intro law
  exact zero_rejected (law left right weights_accepted)

private theorem checkerDepends : ObservationalDependence checkerSignature checkerActual := by
  intro _
  obtain ⟨i,j,k,h⟩ := changes
  exact ⟨(left,right,i),j,k,h⟩

def checkerEvidence : Registration checkerArena (type_of% (@check_sound)) where
  actual := checkerActual
  bridge := Iff.rfl
  variation := ⟨@check_sound, checkerErased, checkerRejected⟩
  sensitivity := SingleDependentReadout.sensitivity _ _ _ checkerRejected
  dependence := checkerDepends

def checkerAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@check_sound) (Realization checkerSignature) Unit Unit where
  unitName := `D5.S3.Geometry.AngularReadouts.TwoSquareTransfer.check_sound.audit
  realizationName := `Reg.D5.S3.Geometry.AngularReadouts.TwoSquareTransfer.checkerEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨checkerArena⟩
  objectArena := .source ⟨checkerArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source checkerArena ⟨checkerEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize checkerSignature (fun _ p j => transfer p.1 p.2.1 p.2.2 j) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.AngularReadouts.TwoSquareTransfer
    definition := none
    coordinates := #[0, 1, 7]
    readouts := #[{
      path := #["body", "body", "body", "arg", "body", "arg", "body", "arg", "body", "arg", "body", "arg", "body", "body", "fn", "arg"]
      stateBinder := 8
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev physicalSignature := SingleDependentReadout.signature Address (fun _ => Address) (fun _ => ℚ)

def physicalActual : Realization physicalSignature :=
  realize physicalSignature (fun _ i j => transfer left right i j) (fun e => nomatch e)
def physicalErased : Realization physicalSignature :=
  realize physicalSignature (fun _ _ _ => 0) (fun e => nomatch e)

abbrev physicalArena : Arena where
  signature := physicalSignature
  Law obs := PolynomialLaw (obs.readout ()) ∧
    transfer left right 63 63 * transfer left right 60 60 ≠
    transfer left right 63 60 * transfer left right 60 63

private theorem physicalRejected : ¬ physicalArena.Law physicalErased := by
  intro law
  exact zero_rejected law.1

private theorem physicalDepends : ObservationalDependence physicalSignature physicalActual := by
  intro _
  exact changes

def physicalEvidence : Registration physicalArena (type_of% (@raw_factor_and_minor)) where
  actual := physicalActual
  bridge := Iff.rfl
  variation := ⟨@raw_factor_and_minor, physicalErased, physicalRejected⟩
  sensitivity := SingleDependentReadout.sensitivity _ _ _ physicalRejected
  dependence := physicalDepends

def physicalAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@raw_factor_and_minor) (Realization physicalSignature) Unit Unit where
  unitName := `D5.S3.Geometry.AngularReadouts.TwoSquareTransfer.raw_factor_and_minor.audit
  realizationName := `Reg.D5.S3.Geometry.AngularReadouts.TwoSquareTransfer.physicalEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨physicalArena⟩
  objectArena := .source ⟨physicalArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source physicalArena ⟨physicalEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize physicalSignature (fun _ i j => transfer left right i j) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.AngularReadouts.TwoSquareTransfer
    definition := none
    coordinates := #[4]
    readouts := #[{
      path := #["fn", "arg", "arg", "body", "arg", "body", "arg", "body", "arg", "body", "arg", "body", "body", "fn", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.AngularReadouts.TwoSquareTransfer
