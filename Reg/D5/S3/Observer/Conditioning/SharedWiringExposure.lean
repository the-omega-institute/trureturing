import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Observer.Conditioning.SharedWiringExposure
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
namespace Reg.D5.S3.Observer.Conditioning.SharedWiringExposure
open Set MeasureTheory
open _root_.D5.S3.Observer.Conditioning.SharedWiringExposure
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev observation : Signature.{1,0,0,0,0} where
  Params := Wiring
  State W := ProbabilityMeasure W.carrier
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ W := Measure (W.carrier × W.carrier)
  Anchor := Empty
  finiteAnchor := inferInstance

def measured : Realization observation :=
  realize observation (fun _ W μ => joint W μ) (fun e => nomatch e)

def erased : Realization observation :=
  realize observation (fun _ _ _ => 0) (fun e => nomatch e)

private def plain : Wiring where
  carrier := Bool
  space := inferInstance
  flip := MeasurableEquiv.refl Bool
  twice := fun _ => rfl

private def point (b : Bool) : ProbabilityMeasure plain.carrier :=
  ⟨Measure.dirac b,Measure.dirac.isProbabilityMeasure⟩

private theorem inequivalent : ¬((point false : Measure plain.carrier)=point true ∨
    Measure.map plain.flip (point false : Measure plain.carrier) = point true) := by
  have diff : (Measure.dirac false : Measure Bool) ≠ Measure.dirac true := by
    intro h
    have bad := congrArg (fun μ : Measure Bool => μ {false}) h
    simp [Measure.dirac_apply'] at bad
  rintro (h|h)
  · exact diff h
  · change Measure.map id (Measure.dirac false) = Measure.dirac true at h
    exact diff (by simpa using h)

private theorem depends : ObservationalDependence observation measured := by
  intro _
  refine ⟨plain,point false,point true,?_⟩
  change joint plain (point false) ≠ joint plain (point true)
  exact fun eq => inequivalent ((shared_wiring_identifies plain (point false) (point true)).mp eq)

abbrev exposureArena : Arena where
  signature := observation
  Law observer := ∀ W, wiringLaw W (observer.readout () W)

private theorem erased_fails : ¬exposureArena.Law erased := by
  intro law
  exact inequivalent ((law plain (point false) (point true)).mp rfl)

def registrationEvidence : Registration exposureArena (type_of% (@shared_wiring_identifies)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@shared_wiring_identifies, erased, erased_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨erased, ?_, ?_, erased_fails⟩
      · intro j h
        exact (h (Subsingleton.elim _ _)).elim
      · funext e
        exact nomatch e
    · intro e
      exact nomatch e
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@shared_wiring_identifies) (Realization observation) Unit Unit where
  unitName := `D5.S3.Observer.Conditioning.SharedWiringExposure.shared_wiring_identifies.audit
  realizationName := `Reg.D5.S3.Observer.Conditioning.SharedWiringExposure.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨exposureArena⟩
  objectArena := .source ⟨exposureArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source exposureArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize observation (fun _ W μ => joint W μ) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The source operand is the full paired-exposure distribution at the selected wiring.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Conditioning.SharedWiringExposure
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

end Reg.D5.S3.Observer.Conditioning.SharedWiringExposure
