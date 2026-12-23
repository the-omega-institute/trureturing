import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.UnitQuaternions.PrimeClockMomentQuotient
import Reg.Support.SingleDependentReadout
import Mathlib.Tactic

noncomputable section
set_option autoImplicit false
open MeasureTheory
namespace Reg.D5.S3.Geometry.UnitQuaternions.PrimeClockMomentQuotient
open _root_.D5.S3.Geometry.UnitQuaternions.PrimeClockMomentQuotient
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.Reg.Support LeanInformationAudit

abbrev clockSignature := SingleDependentReadout.signature Trial (fun _ => Bool) (fun _ => Record)

def measured : Realization clockSignature :=
  realize clockSignature (fun _ t p => pageRead t p) (fun e => nomatch e)

def erased : Realization clockSignature :=
  realize clockSignature (fun _ _ _ => ((fun _ => 0),(0,0,0,0))) (fun e => nomatch e)

private def clock : Trial :=
  ⟨Measure.dirac ClockWitness.left, Measure.dirac ClockWitness.right,
    inferInstance, inferInstance, 1,1,1⟩

private theorem zero_cell : (pageRead clock false).1 (true,true,true) = 0 := by
  simp [pageRead, clock, duration, ClockMask.cellLaw, ClockMask.cellWeight,
    ClockWitness.left, bitCoefficient, D5.S3.Analytic.Probability.BernoulliTriangularLimits.bernoulliPGF, Polynomial.coeff_one]

private theorem one_cell : (pageRead clock true).1 (true,true,true) = 1 := by
  simp [pageRead, clock, duration, ClockMask.cellLaw, ClockMask.cellWeight,
    ClockWitness.right, bitCoefficient, D5.S3.Analytic.Probability.BernoulliTriangularLimits.bernoulliPGF, Polynomial.coeff_one]

private theorem depends : ObservationalDependence clockSignature measured := by
  intro _
  refine ⟨clock, false, true, ?_⟩
  intro h
  change pageRead clock false = pageRead clock true at h
  have eq := congrFun (congrArg Prod.fst h) (true,true,true)
  rw [zero_cell,one_cell] at eq
  norm_num at eq

abbrev clockArena : Arena where
  signature := clockSignature
  Law observer := ∀ t, quotientLaw t (observer.readout () t)

private theorem erased_fails : ¬clockArena.Law erased := by
  intro h
  have eq := congrFun ((h clock).1 true).1 (true,true,true)
  change (0:ℝ) = (pageRead clock true).1 (true,true,true) at eq
  rw [one_cell] at eq
  norm_num at eq

def registrationEvidence : Registration clockArena (type_of% (@prime_clock_moment_quotient)) where
  actual := measured
  bridge := Iff.rfl
  variation := ⟨@prime_clock_moment_quotient, erased, erased_fails⟩
  sensitivity := SingleDependentReadout.sensitivity clockArena.Law measured erased erased_fails
  dependence := depends

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@prime_clock_moment_quotient) (Realization clockSignature) Unit Unit where
  unitName := `D5.S3.Geometry.UnitQuaternions.PrimeClockMomentQuotient.prime_clock_moment_quotient.audit
  realizationName := `Reg.D5.S3.Geometry.UnitQuaternions.PrimeClockMomentQuotient.registrationEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨clockArena⟩
  objectArena := .source ⟨clockArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source clockArena ⟨registrationEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize clockSignature (fun _ t p => pageRead t p) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  -- The state selects the measured duration law inside one fixed three-clock instrument.
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.UnitQuaternions.PrimeClockMomentQuotient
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

end Reg.D5.S3.Geometry.UnitQuaternions.PrimeClockMomentQuotient
