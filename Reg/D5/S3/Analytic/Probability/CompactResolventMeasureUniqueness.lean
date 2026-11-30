import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Analytic.Probability.CompactResolventMeasureUniqueness

/-! Source-bound escape audits for CompactResolventMeasureUniqueness. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

universe u v

open Matrix MeasureTheory RHLinalg Set
open scoped CStarAlgebra ComplexOrder ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator Topology
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit



namespace Reg.D5.S3.Analytic.Probability.CompactResolventMeasureUniqueness

open _root_.CompactResolventMeasureUniqueness


namespace MeasureUniqueness

private abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => Measure unitInterval) (fun _ => Measure unitInterval → Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law L := ∀ (μ ν : Measure unitInterval)
    [IsFiniteMeasure μ] [IsFiniteMeasure ν] {ε : ℝ} (hε : 0 < ε)
    (h : ∀ t ∈ Ioo (0 : ℝ) ε,
      (∫ x : unitInterval, (1 + t * (x : ℝ))⁻¹ ∂μ) =
        ∫ x : unitInterval, (1 + t * (x : ℝ))⁻¹ ∂ν) :
    L.readout () () (μ) (ν)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact h 0 0 (ε := 1) zero_lt_one (fun _ _ => rfl)

def sourceRegistration : Registration arena (type_of% @_root_.CompactResolventMeasureUniqueness.eq_of_unitInterval_resolvent_integrals) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.CompactResolventMeasureUniqueness.eq_of_unitInterval_resolvent_integrals, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.Law actual rejected rejected_law
  dependence := by
    intro _
    let δ : Measure unitInterval := Measure.dirac (0 : unitInterval)
    refine ⟨(), (0 : Measure unitInterval), δ, ?_⟩
    intro h
    have he : δ = 0 := Eq.mp (congrFun h 0) rfl
    have hm := congrArg (fun μ : Measure unitInterval => μ univ) he
    simpa [δ] using hm

set_option linter.style.longLine false in
def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@_root_.CompactResolventMeasureUniqueness.eq_of_unitInterval_resolvent_integrals) (Realization signature) Unit Unit where
  unitName := `CompactResolventMeasureUniqueness.eq_of_unitInterval_resolvent_integrals.__information_unit
  realizationName := `Reg.D5.S3.Analytic.Probability.CompactResolventMeasureUniqueness.MeasureUniqueness.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Probability.CompactResolventMeasureUniqueness
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end MeasureUniqueness

end Reg.D5.S3.Analytic.Probability.CompactResolventMeasureUniqueness
