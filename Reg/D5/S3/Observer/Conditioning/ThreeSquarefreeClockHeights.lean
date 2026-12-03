import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.ThreeSquarefreeClockHeights
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.ThreeSquarefreeClockHeights
open _root_.D5.S3.Observer.Conditioning.ThreeSquarefreeClockHeights
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev matchSignature := SingleDependentReadout.signature Unit (fun _ => Fit) (fun _ => NNReal)
def measured : Realization matchSignature :=
  realize matchSignature (fun _ _ p => discrepancy p) (fun e => nomatch e)
def erased : Realization matchSignature :=
  realize matchSignature (fun _ _ _ => 0) (fun e => nomatch e)

private def basic (o h : ℝ) : Clock := ⟨o,h,fun _ => 0⟩
private def sampleFit (u v : Clock) : Fit :=
  ⟨u,v,∅,{⟨2,Nat.prime_two⟩},{⟨3,Nat.prime_three⟩}⟩

private theorem depends : ObservationalDependence matchSignature measured := by
  intro i
  cases i
  let v := basic 0 0
  let w := basic Real.pi 0
  refine ⟨(),sampleFit v v,sampleFit w v,?_⟩
  intro e
  change discrepancy (sampleFit v v)=discrepancy (sampleFit w v) at e
  have yes : discrepancy (sampleFit v v)=0 := by simp [discrepancy,sampleFit]
  have lost := e.symm.trans yes
  have bad : threeMatch (sampleFit w v) := by
    simpa [discrepancy,threeMatch,and_assoc] using lost
  have eq := bad.1
  exact Circle.exp_pi_ne_one (by simpa [sampleFit,v,w,basic,report] using eq)

abbrev matchArena : Arena where
  signature := matchSignature
  Law observer := ∀ f : Fit, f.a≠f.b → f.a≠f.c → f.b≠f.c →
    observer.readout () () f=0 → f.first.height=f.second.height

private theorem erased_fails : ¬matchArena.Law erased := by
  intro law
  have bad := law (sampleFit (basic 0 0) (basic 0 1))
  have bc : ({⟨2,Nat.prime_two⟩} : Support) ≠ {⟨3,Nat.prime_three⟩} := by decide
  have wrong := bad (by decide) (by decide) bc rfl
  exact zero_ne_one (α:=ℝ) wrong

def registrationEvidence : Registration matchArena (type_of% (@three_reports_force_height)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@three_reports_force_height,erased,erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity matchArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@three_reports_force_height) (Realization matchSignature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.ThreeSquarefreeClockHeights.three_reports_force_height.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.ThreeSquarefreeClockHeights.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨matchArena⟩
  objectArena := .source ⟨matchArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source matchArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize matchSignature (fun _ _ p => discrepancy p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source-bound producer derives escape_from from the source selection for the simultaneous agreement of the three marked circle reports.
  -- CompiledSourceContract.validate requires an empty fromObject and an open continuation.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.ThreeSquarefreeClockHeights
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body","body","body","body","domain","fn","arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Conditioning.ThreeSquarefreeClockHeights
