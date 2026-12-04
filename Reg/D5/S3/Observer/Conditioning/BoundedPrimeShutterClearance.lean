import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.BoundedPrimeShutterClearance
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.BoundedPrimeShutterClearance
open _root_.D5.S3.Observer.Conditioning.BoundedPrimeShutterClearance
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev frameSignature := SingleDependentReadout.signature ℕ (fun _ => ℝ × ℕ) (fun _ => ℝ)

def actualFrame : Realization frameSignature :=
  realize frameSignature (fun _ q s => measured q s) (fun e => nomatch e)

def erased : Realization frameSignature :=
  realize frameSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem depends : ObservationalDependence frameSignature actualFrame := by
  intro _
  refine ⟨1,(1/4,1),(1/4,2),?_⟩
  change measured 1 (1/4,1) ≠ measured 1 (1/4,2)
  have one : tested 1 1 := Or.inl ⟨by decide,by decide⟩
  have two : tested 1 2 := Or.inr ⟨1,by decide,by decide,rfl⟩
  have a : angle (1/4) 1=Real.pi/2 := by unfold angle; norm_num;ring
  have b : angle (1/4) 2=Real.pi := by unfold angle;norm_num
  simp only [measured,ite_eq_left one,ite_eq_left two,
    D5.S3.Observer.Conditioning.BoundedPrimeShutterClearance.read,lowerSq,a,b]
  norm_num

abbrev frameArena : Arena where
  signature := frameSignature
  Law observer := ∀ Q, windowLaw Q (observer.readout () Q)

private theorem erased_fails : ¬frameArena.Law erased := by
  intro law
  have H := (law 1).2.2 (by decide)
  have positive := H.2.2.1.1
  have zero := H.2.2.2.2.2.1
  change (0:ℝ)=sharpSq 1 at zero
  linarith

def registrationEvidence : Registration frameArena (type_of% (@bounded_prime_shutter_clearance)) where
  actual := actualFrame
  bridge := Iff.rfl
  variation := ⟨@bounded_prime_shutter_clearance, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity frameArena.Law actualFrame erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@bounded_prime_shutter_clearance) (Realization frameSignature) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.BoundedPrimeShutterClearance.bounded_prime_shutter_clearance.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.BoundedPrimeShutterClearance.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨frameArena⟩
  objectArena := .source ⟨frameArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source frameArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize frameSignature (fun _ q s => measured q s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The horizon-limited instrument measures the lower squared gain at a physical setting.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.BoundedPrimeShutterClearance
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

end Reg.D5.S3.Observer.Conditioning.BoundedPrimeShutterClearance
