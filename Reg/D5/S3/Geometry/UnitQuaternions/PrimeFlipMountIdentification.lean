import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.UnitQuaternions.PrimeFlipMountIdentification
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Geometry.UnitQuaternions.PrimeFlipMountIdentification
open _root_.D5.S3.Geometry.UnitQuaternions.PrimeFlipMountIdentification
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit
open MeasureTheory

abbrev mountSignature :=
  SingleDependentReadout.signature Experiment (fun _ => Bool) (fun _ => Orientation.Triple)

def measured : Realization mountSignature :=
  realize mountSignature (fun _ e p => mountRead e p) (fun e => nomatch e)

def erased : Realization mountSignature :=
  realize mountSignature (fun _ _ _ => ⟨0, 0, 0⟩) (fun e => nomatch e)

private def exampleClock : Experiment := ⟨Measure.dirac 1, ⟨1, 0, 0⟩, .i⟩

private theorem first_one : firstMoment exampleClock = 1 := by
  simp [firstMoment, PrimeMixture.M1, exampleClock]

private theorem first_integrable : Integrable (id : ℝ → ℝ) exampleClock.duration :=
  integrable_dirac (by simp)
private theorem second_integrable : Integrable (fun x : ℝ => x ^ 2) exampleClock.duration :=
  integrable_dirac (by simp)

private theorem depends : ObservationalDependence mountSignature measured := by
  intro _
  refine ⟨exampleClock, false, true, ?_⟩
  intro h
  change mountRead exampleClock false = mountRead exampleClock true at h
  have actual := prime_flip_mount_identification exampleClock
  rw [actual.2.2.1, (actual.2.2.2 first_integrable second_integrable).1] at h
  have eq := congrArg Orientation.Triple.first h
  change 0 * firstMoment exampleClock = (1 + 0) * firstMoment exampleClock -
    2 * 1 * 0 * secondMoment exampleClock at eq
  norm_num [first_one] at eq

abbrev mountArena : Arena where
  signature := mountSignature
  Law observer := ∀ e, mountLaw e (observer.readout () e)

private theorem erased_fails : ¬mountArena.Law erased := by
  intro law
  have eq := congrArg Orientation.Triple.fixed (law exampleClock).2.2.1
  change (0:ℝ) = 1 * firstMoment exampleClock at eq
  norm_num [first_one] at eq

def registrationEvidence : Registration mountArena (type_of% (@prime_flip_mount_identification)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@prime_flip_mount_identification, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity mountArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@prime_flip_mount_identification) (Realization mountSignature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.PrimeFlipMountIdentification.prime_flip_mount_identification.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.PrimeFlipMountIdentification.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨mountArena⟩
  objectArena := .source ⟨mountArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source mountArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize mountSignature (fun _ e p => mountRead e p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The state selects the installation chart for the same mixed three-clock measurement.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.PrimeFlipMountIdentification
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Geometry.UnitQuaternions.PrimeFlipMountIdentification
