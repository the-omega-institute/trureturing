import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.CommonOriginDegreeLattice
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.CommonOriginDegreeLattice
open _root_.D5.S3.Observer.Conditioning.CommonOriginDegreeLattice
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev degreeSignature := SingleDependentReadout.signature Menu (fun M => Fin M.primes → ℤ) (fun _ => ℤ)
def measured : Realization degreeSignature :=
  realize degreeSignature (fun _ _ v => degree v) (fun e => nomatch e)
def erased : Realization degreeSignature :=
  realize degreeSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def nativeOnly : Menu := ⟨1,0,Fin.elim0⟩

private theorem depends : ObservationalDependence degreeSignature measured := by
  intro _
  refine ⟨nativeOnly,0,1,?_⟩
  change degree (0 : Fin 1 → ℤ) ≠ degree (1 : Fin 1 → ℤ)
  norm_num [degree]

abbrev degreeArena : Arena where
  signature := degreeSignature
  Law observer := ∀ (M : Menu) (v : Fin M.primes → ℤ),
    attainable M v ↔ modulus M ∣ observer.readout () M v

private theorem erased_fails : ¬degreeArena.Law erased := by
  intro law
  have forged := (law nativeOnly 1).mpr (dvd_zero _)
  have impossible := (attainable_iff_degree nativeOnly 1).mp forged
  norm_num [nativeOnly,modulus,degree] at impossible

def registrationEvidence : Registration degreeArena (type_of% (@attainable_iff_degree)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@attainable_iff_degree, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity degreeArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@attainable_iff_degree) (Realization degreeSignature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.CommonOriginDegreeLattice.attainable_iff_degree.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.CommonOriginDegreeLattice.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨degreeArena⟩
  objectArena := .source ⟨degreeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source degreeArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize degreeSignature (fun _ _ v => degree v) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the total signed exponent degree of the native prime vector.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.CommonOriginDegreeLattice
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body","body","arg","arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.CommonOriginDegreeLattice
