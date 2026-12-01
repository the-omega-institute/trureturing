import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.WrappedGyroscope.EightRowWaistFrame
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Geometry.WrappedGyroscope.EightRowWaistFrame
open _root_.D5.S3.Geometry.WrappedGyroscope.EightRowWaistFrame
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev frameSig : Signature := SingleDependentReadout.signature Unit (fun _ => Frame) (fun _ => Frame)
def frameActual : Realization frameSig := realize frameSig (fun _ _ x => x) (fun x => nomatch x)
def frameErased : Realization frameSig := realize frameSig (fun _ _ _ => block 0) (fun x => nomatch x)
private theorem frameDependence : ObservationalDependence frameSig frameActual := by
  intro _
  refine ⟨(),block 0,block 1,?_⟩
  intro h
  have v := congrArg Frame.x h
  norm_num [frameActual,realize,block] at v


abbrev frameArena : Arena where
  signature := frameSig
  Law R := ∀ m : Frame, meanSquare (R.readout () () m)=(energy m+diagonalEnergy m)/16 ∧ energy m≤10*(peak m)^2 ∧
    (energy m=10*(peak m)^2 ↔ twoAt m.x m.y (third m) (peak m) ∧ oneAt m.a m.b m.c (2*peak m))

private theorem frameFails : ¬frameArena.Law frameErased := by
  intro h
  have e := (h (block 1)).1
  norm_num [frameErased,realize,block,energy,diagonalEnergy,third,meanSquare,row,Fin.sum_univ_succ] at e

def frameEvidence : Registration frameArena (type_of% (@readout_energy_peak)) where
  actual := frameActual
  bridge := Iff.rfl
  variation := ⟨@readout_energy_peak,frameErased,frameFails⟩
  sensitivity := SingleDependentReadout.sensitivity frameArena.Law frameActual frameErased frameFails
  dependence := frameDependence

def frameRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@readout_energy_peak) (Realization frameSig) Unit Unit where
  unitName := `D5.S3.Geometry.WrappedGyroscope.EightRowWaistFrame.readout_energy_peak.audit
  realizationName := `Reg.D5.S3.Geometry.WrappedGyroscope.EightRowWaistFrame.frameEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨frameArena⟩
  objectArena := .source ⟨frameArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source frameArena ⟨frameEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize frameSig (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for m : Frame.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.WrappedGyroscope.EightRowWaistFrame
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","fn","arg","fn","arg","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev scaleSig : Signature := SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)
def scaleActual : Realization scaleSig := realize scaleSig (fun _ _ x => x) (fun x => nomatch x)
def scaleErased : Realization scaleSig := realize scaleSig (fun _ _ _ => 0) (fun x => nomatch x)
private theorem scaleDependence : ObservationalDependence scaleSig scaleActual := by
  intro _
  refine ⟨(),0,1,?_⟩
  norm_num [scaleActual,realize]


abbrev scaleArena : Arena where
  signature := scaleSig
  Law R := ∀ t : ℝ, energy (block (R.readout () () t))=10*t^2 ∧ peak (block t)=|t| ∧
    (∀ m : Frame, energy m=10*t^2 → |t|≤peak m)

private theorem scaleFails : ¬scaleArena.Law scaleErased := by
  intro h
  have e := (h (1)).1
  norm_num [scaleErased,realize,block,energy,diagonalEnergy,third,meanSquare,row,Fin.sum_univ_succ] at e

def scaleEvidence : Registration scaleArena (type_of% (@block_extremizer)) where
  actual := scaleActual
  bridge := Iff.rfl
  variation := ⟨@block_extremizer,scaleErased,scaleFails⟩
  sensitivity := SingleDependentReadout.sensitivity scaleArena.Law scaleActual scaleErased scaleFails
  dependence := scaleDependence

def scaleRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@block_extremizer) (Realization scaleSig) Unit Unit where
  unitName := `D5.S3.Geometry.WrappedGyroscope.EightRowWaistFrame.block_extremizer.audit
  realizationName := `Reg.D5.S3.Geometry.WrappedGyroscope.EightRowWaistFrame.scaleEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨scaleArena⟩
  objectArena := .source ⟨scaleArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source scaleArena ⟨scaleEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scaleSig (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for t : ℝ.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.WrappedGyroscope.EightRowWaistFrame
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","fn","arg","fn","arg","arg","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]
end Reg.D5.S3.Geometry.WrappedGyroscope.EightRowWaistFrame
