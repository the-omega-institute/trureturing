import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.UnitQuaternions.BlindAxisFidelity
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

open Filter Topology
noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Geometry.UnitQuaternions.BlindAxisFidelity
open _root_.D5.S3.Geometry.UnitQuaternions.BlindAxisFidelity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

open Matrix
open scoped Quaternion
open _root_.D5.S3.Geometry.UnitQuaternions.HurwitzEndpointMoment (Address)
open _root_.D5.S3.LinearAlgebra.Matrix.TransportTableSigns (Rotation Table)

abbrev signalSig : Signature := SingleDependentReadout.signature Unit (fun _ => ℍ[ℝ]) (fun _ => ℍ[ℝ])
def signalActual : Realization signalSig := realize signalSig (fun _ _ x => x) (fun e => nomatch e)
def signalErased : Realization signalSig := realize signalSig (fun _ _ _ => 0) (fun e => nomatch e)
private theorem signalDependence : ObservationalDependence signalSig signalActual := by
  intro _
  refine ⟨(),0,1,?_⟩
  change (0:ℍ[ℝ])≠1
  exact zero_ne_one

abbrev signalArena : Arena where
  signature := signalSig
  Law observer := ∀ (q p : ℍ[ℝ]) (_hq : Quaternion.normSq q=1)
    (_hp : Quaternion.normSq p=1) (R : Rotation),
    (∀ n : Axis, blindEq q p n ↔ radius (observer.readout () () q) n=radius p n) ∧
    ∑ i, radius q ((R:Table) i)=1+2*q.re^2 ∧
    ((∀ i, blindEq q p ((R:Table) i)) → q.re^2=p.re^2)

private theorem signalFails : ¬ signalArena.Law signalErased := by
  intro h
  have norm : Quaternion.normSq (1:ℍ[ℝ])=1 := map_one _
  have yes := ((frame_recovery 1 1 norm norm 1).1 (0:Axis)).mpr rfl
  have e := ((h (1:ℍ[ℝ]) 1 norm norm 1).1 (0:Axis)).mp yes
  norm_num [signalErased,realize,radius,vector,dotProduct,Fin.sum_univ_three,Pi.zero_apply] at e

def signalEvidence : Registration signalArena (type_of% (@frame_recovery)) where
  actual := signalActual
  bridge := Iff.rfl
  variation := ⟨@frame_recovery,signalErased,signalFails⟩
  sensitivity := SingleDependentReadout.sensitivity signalArena.Law signalActual signalErased signalFails
  dependence := signalDependence

def signalRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@frame_recovery) (Realization signalSig) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.BlindAxisFidelity.frame_recovery.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.BlindAxisFidelity.signalEvidence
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
    owner := `D5.S3.Geometry.UnitQuaternions.BlindAxisFidelity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","body","fn","arg","body","arg","fn","arg","fn","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev addressSig : Signature := SingleDependentReadout.signature Unit (fun _ => List Address) (fun _ => List Address)
def addressActual : Realization addressSig := realize addressSig (fun _ _ x => x) (fun e => nomatch e)
def addressErased : Realization addressSig := realize addressSig (fun _ _ _ => []) (fun e => nomatch e)
private theorem addressDependence : ObservationalDependence addressSig addressActual := by
  intro _
  refine ⟨(),[],[(true,true,true)],?_⟩
  change ([] : List Address)≠[_]
  simp

abbrev addressArena : Arena where
  signature := addressSig
  Law observer :=
    (∀ i, oblique i ⬝ᵥ oblique i=1) ∧ Matrix.det (oblique : Table)≠0 ∧
    (∃ w v : List Address, (native (observer.readout () () w)).re^2=1/4 ∧ (native v).re^2=0 ∧
      ∀ i, blindEq (native w) (native v) (oblique i) ∧
        radius (native w) (oblique i)=(![1/3,1/3,9/35] : Axis) i) ∧
    ¬∃ decode : Axis → ℝ, ∀ w : List Address,
      decode (fun i => radius (native w) (oblique i))=(native w).re^2

private theorem addressFails : ¬ addressArena.Law addressErased := by
  intro h
  obtain ⟨w,v,e,_⟩ := h.2.2.1
  norm_num [addressErased,realize,native] at e

def addressEvidence : Registration addressArena (type_of% (@native_obstruction)) where
  actual := addressActual
  bridge := Iff.rfl
  variation := ⟨@native_obstruction,addressErased,addressFails⟩
  sensitivity := SingleDependentReadout.sensitivity addressArena.Law addressActual addressErased addressFails
  dependence := addressDependence

def addressRegistration : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@native_obstruction) (Realization addressSig) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.BlindAxisFidelity.native_obstruction.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.BlindAxisFidelity.addressEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨addressArena⟩
  objectArena := .source ⟨addressArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source addressArena ⟨addressEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize addressSig (fun _ _ e => e) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the address.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.BlindAxisFidelity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg","arg","fn","arg","arg","body","arg","body","fn","arg","fn","arg","fn","arg","arg","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.UnitQuaternions.BlindAxisFidelity
