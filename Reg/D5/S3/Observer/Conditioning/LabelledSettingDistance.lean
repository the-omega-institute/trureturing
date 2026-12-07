import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.LabelledSettingDistance
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.LabelledSettingDistance
open _root_.D5.S3.Observer.Conditioning.LabelledSettingDistance
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev blockSignature := SingleDependentReadout.signature Menu (fun _ => Point × Point) (fun _ => ℕ)
def measured : Realization blockSignature :=
  realize blockSignature (fun _ menu states => observed menu states) (fun e => nomatch e)
def erased : Realization blockSignature :=
  realize blockSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def two : Menu := ⟨2,fun i => if i.val=0 then (1,0) else (3/5,4/5)⟩
private def east : Point := (1,0)
private def north : Point := (0,1)
private theorem good : separated two.2 := by
  unfold two
  constructor
  · intro i
    fin_cases i <;> norm_num [two,unit,Fin.isValue]
  · intro i j ne
    fin_cases i <;> fin_cases j <;> norm_num [two,Fin.isValue] at *
private theorem east_unit : unit east := by norm_num [unit,east]
private theorem north_unit : unit north := by norm_num [unit,north]
private theorem different : east≠north := by simp [east,north]

private theorem depends : ObservationalDependence blockSignature measured := by
  intro _
  refine ⟨two,(east,east),(east,north),?_⟩
  change observed two (east,east) ≠ observed two (east,north)
  have lower := (exact_group_distance two (east,north) good (by decide) east_unit north_unit different).1
  have zero : observed two (east,east)=0 := by simp [observed,distance]
  rw [zero]
  change 2-1 ≤ observed two (east,north) at lower
  omega

abbrev blockArena : Arena where
  signature := blockSignature
  Law observer := ∀ (menu : Menu) (states : Point × Point), separated menu.2 → 0<menu.1 →
    unit states.1 → unit states.2 → states.1≠states.2 →
    menu.1-1≤observer.readout () menu states ∧
      ∃ v w : Point, unit v ∧ unit w ∧ v≠w ∧ distance menu.2 v w=menu.1-1

private theorem erased_fails : ¬blockArena.Law erased := by
  intro law
  have bad := (law two (east,north) good (by decide) east_unit north_unit different).1
  change 2-1≤(0:ℕ) at bad
  omega

def registrationEvidence : Registration blockArena (type_of% (@exact_group_distance)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@exact_group_distance, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity blockArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exact_group_distance) (Realization blockSignature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.LabelledSettingDistance.exact_group_distance.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.LabelledSettingDistance.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨blockArena⟩
  objectArena := .source ⟨blockArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source blockArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize blockSignature (fun _ menu states => observed menu states) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the number of unequal labelled blocks in the two direction words.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.LabelledSettingDistance
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","body","body","body","body","body","fn","arg","arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.LabelledSettingDistance
