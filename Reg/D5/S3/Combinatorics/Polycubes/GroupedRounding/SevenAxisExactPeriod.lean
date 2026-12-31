import D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisExactPeriod
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source realization for the exact seven-axis common period. -/

namespace Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisExactPeriod

open Finset LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Combinatorics.Polycubes
open _root_.D5.S3.Combinatorics.Polycubes.GroupedRounding
open FiniteOddRadiusOnset SevenAxisExactPeriod UniformOddRadiusPeriod
open OddPeriodVertexBound (halfPeriod)
open OddRadiusOneExceptionCutoffLowerBound CooperativeFillTime ConvexFillRate

set_option autoImplicit false

private abbrev periodSignature := Reg.Support.SingleDependentReadout.signature Unit
  (fun _ => ℕ) (fun _ => Bool)

private noncomputable def periodReadout : Realization periodSignature :=
  realize periodSignature (fun _ _ p => @decide (PhysicalCommonPeriod 7 p) (Classical.propDecidable _))
    (fun e => nomatch e)

private def neverPeriod : Realization periodSignature :=
  realize periodSignature (fun _ _ _ => false) (fun e => nomatch e)

private abbrev periodArena : Arena where
  signature := periodSignature
  Law R := ∀ p, R.readout () () p = true ↔ 2520 ∣ p

private theorem never_rejected : ¬ periodArena.Law neverPeriod := by
  intro law
  exact Bool.noConfusion ((law 2520).mpr dvd_rfl)

private theorem period_bridge : (type_of% @physical_common_period_seven_iff) ↔
    periodArena.Law periodReadout := by
  unfold periodArena periodReadout realize
  change (∀ p, PhysicalCommonPeriod 7 p ↔ 2520 ∣ p) ↔
    (∀ p, @decide (PhysicalCommonPeriod 7 p) (Classical.propDecidable _) = true ↔ 2520 ∣ p)
  simp only [decide_eq_true_eq]

private theorem period_dependence : ObservationalDependence periodSignature periodReadout := by
  classical
  intro role
  refine ⟨(), 0, 1, ?_⟩
  change @decide (PhysicalCommonPeriod 7 0) (Classical.propDecidable _) ≠
    @decide (PhysicalCommonPeriod 7 1) (Classical.propDecidable _)
  have atZero := (physical_common_period_seven_iff 0).mpr (dvd_zero 2520)
  have atOne : ¬ PhysicalCommonPeriod 7 1 := fun h =>
    (by decide : ¬ 2520 ∣ (1 : ℕ)) ((physical_common_period_seven_iff 1).mp h)
  rw [decide_eq_true atZero, decide_eq_false atOne]
  decide

noncomputable def periodFamily :
    Registration periodArena (type_of% @physical_common_period_seven_iff) where
  actual := periodReadout
  bridge := period_bridge
  variation := ⟨period_bridge.mp physical_common_period_seven_iff, neverPeriod, never_rejected⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ never_rejected
  dependence := period_dependence

noncomputable def periodAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@physical_common_period_seven_iff) (Realization periodSignature) Unit Unit where
  unitName := Lean.Name.str ``physical_common_period_seven_iff "__information_unit"
  realizationName := ``periodFamily
  realizationSource := none
  generated := false
  arena := .source ⟨periodArena⟩
  objectArena := .source ⟨periodArena⟩
  catalog := .anonymous
  localNames := false
  realization := .source periodArena ⟨periodFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize periodSignature
    (fun _ _ p => @decide (PhysicalCommonPeriod 7 p) (Classical.propDecidable _)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisExactPeriod
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := true }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Combinatorics.Polycubes.GroupedRounding.SevenAxisExactPeriod
