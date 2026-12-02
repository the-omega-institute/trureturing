import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Analytic.Interpolation.PortExceptionalCenterOrder
import Reg.Support.SingleDependentReadout

/-! Source-bound limit observations for the exact scalar and physical fifth-order gaps. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.Interpolation.PortExceptionalCenterOrder

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.PortExceptionalCenterOrder
open Filter LeanInformationAudit
open scoped Topology

private abbrev limitSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit
    (fun _ => ℝ → ℝ) (fun _ => Filter ℝ → Filter ℝ → Prop)

private def limitActual : Realization limitSignature :=
  realize limitSignature (fun _ _ f => Tendsto f) (fun e => nomatch e)

private def limitRejected : Realization limitSignature :=
  realize limitSignature (fun _ _ _ _ _ => False) (fun e => nomatch e)

private theorem limitDependence : ObservationalDependence limitSignature limitActual := by
  intro role
  refine ⟨(), (fun _ => 0), (fun _ => 1), ?_⟩
  intro h
  have hzero : Tendsto (fun _ : ℝ => (0 : ℝ)) (pure 0) (𝓝 0) := tendsto_const_nhds
  have honeAtZero : Tendsto (fun _ : ℝ => (1 : ℝ)) (pure 0) (𝓝 0) :=
    Eq.mp (congrFun (congrFun h (pure 0)) (𝓝 0)) hzero
  have honeAtOne : Tendsto (fun _ : ℝ => (1 : ℝ)) (pure 0) (𝓝 1) := tendsto_const_nhds
  exact zero_ne_one (tendsto_nhds_unique honeAtZero honeAtOne)

private abbrev scalarArena : Arena where
  signature := limitSignature
  Law R := ∀ {b : ℝ}, 0 < b →
    R.readout () () (fun ε : ℝ => exceptionalScalarGap b ε / ε ^ 5)
      (𝓝[Set.Ioi 0] 0) (𝓝 (-15 / (4 * b ^ 6)))

private theorem scalarRejected : ¬ scalarArena.Law limitRejected := by
  intro h
  exact @h 1 zero_lt_one

def scalarFamily : Registration scalarArena (type_of% @exceptionalScalarGap_fifth) where
  actual := limitActual
  bridge := Iff.rfl
  variation := ⟨@exceptionalScalarGap_fifth, limitRejected, scalarRejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    scalarArena.Law limitActual limitRejected scalarRejected
  dependence := limitDependence

def scalarAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exceptionalScalarGap_fifth) (Realization limitSignature) Unit Unit where
  unitName := `PortExceptionalCenterOrder.exceptionalScalarGap_fifth.audit
  realizationName := `Reg.D5.S3.Analytic.Interpolation.PortExceptionalCenterOrder.scalarFamily
  realizationSource := none
  generated := false
  arena := .source ⟨scalarArena⟩
  objectArena := .source ⟨scalarArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source scalarArena ⟨scalarFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize limitSignature (fun _ _ f => Tendsto f) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Interpolation.PortExceptionalCenterOrder
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev physicalArena : Arena where
  signature := limitSignature
  Law R := ∀ {a z : ℝ}, 0 < a + z →
    R.readout () () (fun ε : ℝ =>
      (exceptionalCenteredInverse true a (a + z) z ε 0 0 -
        exceptionalCenteredInverse false a (a + z) z ε 0 0) / ε ^ 5)
      (𝓝[Set.Ioi 0] 0) (𝓝 (-5 / (2 * (a + z) ^ 6)))

private theorem physicalRejected : ¬ physicalArena.Law limitRejected := by
  intro h
  exact @h 1 0 (by norm_num)

def physicalFamily : Registration physicalArena (type_of% @exceptional_physical_gap_fifth) where
  actual := limitActual
  bridge := Iff.rfl
  variation := ⟨@exceptional_physical_gap_fifth, limitRejected, physicalRejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    physicalArena.Law limitActual limitRejected physicalRejected
  dependence := limitDependence

def physicalAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exceptional_physical_gap_fifth) (Realization limitSignature) Unit Unit where
  unitName := `PortExceptionalCenterOrder.exceptional_physical_gap_fifth.audit
  realizationName := `Reg.D5.S3.Analytic.Interpolation.PortExceptionalCenterOrder.physicalFamily
  realizationSource := none
  generated := false
  arena := .source ⟨physicalArena⟩
  objectArena := .source ⟨physicalArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source physicalArena ⟨physicalFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize limitSignature (fun _ _ f => Tendsto f) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Interpolation.PortExceptionalCenterOrder
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "fn", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.Interpolation.PortExceptionalCenterOrder
