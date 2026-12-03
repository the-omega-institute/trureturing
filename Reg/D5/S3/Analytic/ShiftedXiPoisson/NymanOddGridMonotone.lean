import D5.S3.Analytic.ShiftedXiPoisson.NymanOddGridMonotone
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Observe the threshold at the current even order in the successor comparison. -/

set_option autoImplicit false

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanOddGridMonotone

open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanOddGridAsymptotic (threshold)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanOddGridMonotone (threshold_successor_order)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ n => threshold n) (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

private def arena : Arena where
  signature := signature
  Law r := ∀ {n : ℕ}, Even n → 0 < n →
    (1 / 2 : ℝ) < threshold (n + 2) ∧ threshold (n + 2) < r.readout () () n

private theorem rejected_law : ¬ arena.Law zeroReadout := by
  intro h
  have hOrder := h (n := 2) ⟨1, rfl⟩ (by decide)
  change (1 / 2 : ℝ) < threshold (2 + 2) ∧ threshold (2 + 2) < 0 at hOrder
  linarith [hOrder.1, hOrder.2]

private theorem dependence : ObservationalDependence signature actual := by
  intro _
  exact ⟨(), 4, 2, (threshold_successor_order (n := 2) ⟨1, rfl⟩ (by decide)).2.ne⟩

def family : Registration arena (type_of% @threshold_successor_order) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨threshold_successor_order, zeroReadout, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual
    zeroReadout rejected_law
  dependence := dependence

def audit : LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@threshold_successor_order) (Realization signature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanOddGridMonotone.threshold_successor_order.audit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanOddGridMonotone.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature actual.readout actual.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanOddGridMonotone
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanOddGridMonotone
