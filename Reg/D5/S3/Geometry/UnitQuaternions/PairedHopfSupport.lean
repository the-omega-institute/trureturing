import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.UnitQuaternions.PairedHopfSupport
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

open Filter Topology
noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Geometry.UnitQuaternions.PairedHopfSupport
open _root_.D5.S3.Geometry.UnitQuaternions.PairedHopfSupport
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

open _root_.D5.S3.Geometry.UnitQuaternions.HurwitzEndpointMoment (Gate)
abbrev sig : Signature := SingleDependentReadout.signature Unit (fun _ => Gate) (fun _ => Gate)
def actual : Realization sig := realize sig (fun _ _ g => g) (fun x => nomatch x)
private def silent : Gate := ((false,false,false),(false,false,false))
private def loud : Gate := ((false,false,false),(true,true,true))
def erased : Realization sig := realize sig (fun _ _ _ => silent) (fun x => nomatch x)
private theorem observed : ObservationalDependence sig actual := by
  intro _
  refine ⟨(),silent,loud,?_⟩
  change silent ≠ loud
  decide

abbrev arena : Arena where
  signature := sig
  Law R :=
    (∀ (g : Gate) (d : ℝ),
      (∀ x : Spin, paired g x = -2*dot (normal g) (pointer g x : Q)) ∧
      ((∃ x : Spin, paired g x = d) ↔ d^2 ≤ (76/181)^2*((widthCode (R.readout () () g):ℝ)/16))) ∧
    (∀ g : Gate, widthCode g=0 ∨ widthCode g=8 ∨ widthCode g=16) ∧
    (Finset.univ.filter (fun g : Gate => widthCode g=0)).card=16 ∧
    (Finset.univ.filter (fun g : Gate => widthCode g=8)).card=32 ∧
    (Finset.univ.filter (fun g : Gate => widthCode g=16)).card=16

private theorem fails : ¬arena.Law erased := by
  intro law
  have hz : widthCode silent=0 := by decide
  have hpos : widthCode loud=8 := by decide
  have neg := (law.1 loud (1/10)).2.mp ((paired_range.1 loud (1/10)).2.mpr (by rw [hpos]; norm_num))
  change (1/10:ℝ)^2 ≤ (76/181)^2*((widthCode silent:ℝ)/16) at neg
  rw [hz] at neg
  norm_num at neg

def evidence : Registration arena (type_of% (@paired_range)) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨paired_range,erased,fails⟩
  sensitivity := SingleDependentReadout.sensitivity arena.Law actual erased fails
  dependence := observed
def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@paired_range) (Realization sig) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.PairedHopfSupport.paired_range.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.PairedHopfSupport.evidence
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨evidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize sig (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the gate address.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.PairedHopfSupport
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["fn","arg","body","body","arg","arg","arg","arg","fn","arg","arg","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]



end Reg.D5.S3.Geometry.UnitQuaternions.PairedHopfSupport
