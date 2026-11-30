import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.UniverseSingleReadout
import D5.S3.Quantum.Recovery.DefectMoments.PetzPhysicalPencilMeasureIdentity

/-! Source-bound escape audits for PetzPhysicalPencilMeasureIdentity. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

universe u v

open Matrix MeasureTheory RHLinalg Set
open scoped CStarAlgebra ComplexOrder ENNReal Matrix MatrixOrder Matrix.Norms.L2Operator Topology
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

open _root_.D5.S3.Quantum.Recovery.DefectMoments.PetzCompactHelstromLaw (compactHelstromMeasure)
open _root_.PetzCompactSpectralLaw (moment)

namespace Reg.D5.S3.Quantum.Recovery.DefectMoments.PetzPhysicalPencilMeasureIdentity

open _root_.PetzPhysicalPencilMeasureIdentity


namespace PhysicalMeasure

private abbrev signature : Signature :=
  Reg.Support.UniverseSingleReadout.signature Unit (fun _ => Measure unitInterval) (fun _ => Measure unitInterval → Prop)

private def actual : Realization signature :=
  realize signature (fun _ _ x y => x = y) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ _ => False) (fun e => nomatch e)

private abbrev arena : Arena where
  signature := signature
  Law L := ∀ {a : Type u} {e : Type v} [Fintype a] [DecidableEq a] [Fintype e] [DecidableEq e]
    {X R : Matrix (a × e) (a × e) ℂ} (hX : X.PosSemidef) (hR : R.PosSemidef)
    {B : ℝ} (hB : 1 ≤ B) (hDom : R ≤ B • X) :
    ∃ μ : Measure unitInterval,
      L.readout () () (μ) (compactHelstromMeasure (partialTraceRightLinear a e) R X B) ∧
      μ univ = ENNReal.ofReal (∫ v in Ioi (0 : ℝ), ‖physicalAmplitude hX R v‖ ^ 2) ∧
      ∀ f : C(unitInterval, ℝ),
        IntegrableOn (moment (physicalOperator hX R B) (physicalAmplitude hX R) f) (Ioi 0) ∧
        (∫ x, f x ∂μ) =
          ∫ v in Ioi (0 : ℝ), moment (physicalOperator hX R B) (physicalAmplitude hX R) f v

private theorem rejected_law : ¬ arena.{u,v}.Law rejected := by
  intro h
  let a := ULift.{u} Unit
  let e := ULift.{v} Unit
  let X : Matrix (a × e) (a × e) ℂ := 0
  have h0 : X.PosSemidef := Matrix.PosSemidef.zero
  have hdom : X ≤ (1 : ℝ) • X := by rw [one_smul]
  obtain ⟨_, hbad, _, _⟩ := h h0 h0 le_rfl hdom
  exact hbad

def sourceRegistration : Registration arena.{u,v} (type_of% @_root_.PetzPhysicalPencilMeasureIdentity.exists_physicalPencilMeasure_eq_compactHelstromMeasure.{u,v}) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@_root_.PetzPhysicalPencilMeasureIdentity.exists_physicalPencilMeasure_eq_compactHelstromMeasure.{u,v}, rejected, rejected_law⟩
  sensitivity := Reg.Support.UniverseSingleReadout.sensitivity arena.{u,v}.Law actual rejected rejected_law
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
    (@_root_.PetzPhysicalPencilMeasureIdentity.exists_physicalPencilMeasure_eq_compactHelstromMeasure.{u,v}) (Realization signature) Unit Unit where
  unitName := `PetzPhysicalPencilMeasureIdentity.exists_physicalPencilMeasure_eq_compactHelstromMeasure.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Recovery.DefectMoments.PetzPhysicalPencilMeasureIdentity.PhysicalMeasure.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x y => x = y) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Recovery.DefectMoments.PetzPhysicalPencilMeasureIdentity
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "arg", "body", "fn", "arg", "fn",
        "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end PhysicalMeasure

end Reg.D5.S3.Quantum.Recovery.DefectMoments.PetzPhysicalPencilMeasureIdentity
