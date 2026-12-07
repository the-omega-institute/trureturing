import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.ParityHopfDescent
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.ParityHopfDescent
open _root_.D5.S3.Observer.Conditioning.ParityHopfDescent
open scoped Quaternion
open _root_.D5.S3.Quantum.AURICOmega.QuaternionRayKernel
open _root_.D5.S3.Quantum.AURICOmega.QuaternionComparisonModel
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev hopfSignature := SingleDependentReadout.signature Unit (fun _ => Mark) (fun _ => Spin → ℝ)
def measured : Realization hopfSignature :=
  realize hopfSignature (fun _ _ p => profile p) (fun e => nomatch e)
def erased : Realization hopfSignature :=
  realize hopfSignature (fun _ _ m _ => m.turn) (fun e => nomatch e)

private theorem depends : ObservationalDependence hopfSignature measured := by
  intro _
  refine ⟨(),⟨1,0⟩,⟨unitJ,0⟩,?_⟩
  change profile ⟨1,0⟩ ≠ profile ⟨unitJ,0⟩
  intro eq
  have pair := congrFun eq (1 : Spin)
  simp [profile] at pair
  have diagonal : rayKernel 1 1 = 1 := (rayKernel_eq_one_iff 1 1).mpr
    ⟨1,⟨rfl,rfl⟩,by simp⟩
  have byPhase := (rayKernel_eq_one_iff 1 unitJ).mp (pair.symm.trans diagonal)
  rcases byPhase with ⟨c,hc,e⟩
  rw [one_mul] at e
  rw [← e] at hc
  norm_num [unitJ] at hc

abbrev hopfArena : Arena where
  signature := hopfSignature
  Law observer := ∀ (x : Spin) (r : ℝ), descentLaw (observer.readout () ()) x r

private theorem erased_fails : ¬hopfArena.Law erased := by
  intro law
  have common := (law 1 0).1 (1/8)
  have bad := congrFun common (1 : Spin)
  change (1/8 : ℝ)=0 at bad
  norm_num at bad

def registrationEvidence : Registration hopfArena (type_of% (@hopf_parity_obstruction)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@hopf_parity_obstruction, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity hopfArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@hopf_parity_obstruction) (Realization hopfSignature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.ParityHopfDescent.hopf_parity_obstruction.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.ParityHopfDescent.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨hopfArena⟩
  objectArena := .source ⟨hopfArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source hopfArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize hopfSignature (fun _ _ p => profile p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the full unit-spinor ray profile at the supplied mark.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.ParityHopfDescent
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","fn","fn","arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.ParityHopfDescent
