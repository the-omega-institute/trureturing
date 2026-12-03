import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.UnitQuaternions.PairedApertureElimination
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

open Filter Topology
noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Geometry.UnitQuaternions.PairedApertureElimination
open _root_.D5.S3.Geometry.UnitQuaternions.PairedApertureElimination
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

open Matrix
open scoped Quaternion
open _root_.D5.S3.Geometry.UnitQuaternions.HurwitzEndpointMoment (Address)

abbrev signalSig : Signature := SingleDependentReadout.signature Unit (fun _ => Spin) (fun _ => Spin)
def signalActual : Realization signalSig := realize signalSig (fun _ _ x => x) (fun e => nomatch e)
def signalErased : Realization signalSig := realize signalSig (fun _ _ _ => 0) (fun e => nomatch e)
private theorem signalDependence : ObservationalDependence signalSig signalActual := by
  intro _
  refine ⟨(),0,1,?_⟩
  change (0:Spin)≠1
  exact zero_ne_one

abbrev signalArena : Arena where
  signature := signalSig
  Law observer := ∀ (q : Spin),
    (axial q≠transverse q → eliminate (axial q) (transverse q) (q.re^2) (q.imI^2)
      (exposure side q) (exposure plus q) (exposure minus q)=y (observer.readout () () q)) ∧
    ∀ p : Spin, records q=records p →
      ((h q=h p ∧ y q=y p) ∨ (h q=y p ∧ y q=h p)) ∧
      (q.imI^2<q.re^2 → adaptive q=adaptive p → y q=y p)

private theorem signalFails : ¬ signalArena.Law signalErased := by
  intro h
  let q : Spin := ⟨0,0,1,1⟩
  have diff : axial q ≠ transverse q := by norm_num [q,axial,transverse]
  have observed := (h q).1 diff
  rw [(cross_recovery q).1 diff] at observed
  norm_num [signalErased,realize,y,q] at observed

def signalEvidence : Registration signalArena (type_of% (@cross_recovery)) where
  actual := signalActual
  bridge := Iff.rfl
  variation := ⟨@cross_recovery,signalErased,signalFails⟩
  sensitivity := SingleDependentReadout.sensitivity signalArena.Law signalActual signalErased signalFails
  dependence := signalDependence

def signalRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cross_recovery) (Realization signalSig) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.PairedApertureElimination.cross_recovery.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.PairedApertureElimination.signalEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨signalArena⟩
  objectArena := .source ⟨signalArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source signalArena ⟨signalEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signalSig (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the signal.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.PairedApertureElimination
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","fn","arg","body","arg","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev extraSig : Signature := SingleDependentReadout.signature Unit (fun _ => Spin) (fun _ => Spin)
def extraActual : Realization extraSig := realize extraSig (fun _ _ x => x) (fun e => nomatch e)
def extraErased : Realization extraSig := realize extraSig (fun _ _ _ => 0) (fun e => nomatch e)
private theorem extraDependence : ObservationalDependence extraSig extraActual := by
  intro _
  refine ⟨(),0,1,?_⟩
  change (0:Spin)≠1
  exact zero_ne_one

abbrev extraArena : Arena where
  signature := extraSig
  Law observer :=
    (∀ a b : ℝ, let q : Spin := ⟨a,b,a,-b⟩
                let p : Spin := ⟨a,-b,a,b⟩
                records q=records p ∧ y q = -2*a*b ∧ y p=2*a*b ∧
                exposure (fourth true) q=(a-b)^2 ∧ exposure (fourth true) p=(a+b)^2) ∧
    ∃ q p : Spin, Quaternion.normSq q=1 ∧ Quaternion.normSq p=1 ∧
      records q=records p ∧ |q.imI|<q.re ∧ |p.imI|<p.re ∧
      y q ≠ y p ∧ adaptive (observer.readout () () q)=1/5 ∧ adaptive p=4/5 ∧
      ¬ ∃ decode : Data → ℝ, ∀ v : Spin, Quaternion.normSq v=1 → |v.imI|<v.re →
        decode (records v)=y v

private theorem extraFails : ¬ extraArena.Law extraErased := by
  intro h
  obtain ⟨q,p,_,_,_,_,_,_,bad,_,_⟩ := h.2
  norm_num [extraErased,realize,adaptive,contrast,exposure] at bad

def extraEvidence : Registration extraArena (type_of% (@balanced_obstruction)) where
  actual := extraActual
  bridge := Iff.rfl
  variation := ⟨@balanced_obstruction,extraErased,extraFails⟩
  sensitivity := SingleDependentReadout.sensitivity extraArena.Law extraActual extraErased extraFails
  dependence := extraDependence

def extraRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@balanced_obstruction) (Realization extraSig) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.PairedApertureElimination.balanced_obstruction.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.PairedApertureElimination.extraEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨extraArena⟩
  objectArena := .source ⟨extraArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source extraArena ⟨extraEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize extraSig (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the extra.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.PairedApertureElimination
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg","arg","body","arg","body","arg","arg","arg","arg","arg","arg","fn","arg","fn","arg","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.UnitQuaternions.PairedApertureElimination
