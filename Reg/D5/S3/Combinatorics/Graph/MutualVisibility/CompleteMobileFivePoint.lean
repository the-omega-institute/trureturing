import D5.S3.Combinatorics.Graph.MutualVisibility.CompleteMobileFivePoint
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Registration of occupied-set cardinality on the actual five-point segment graph. -/

set_option autoImplicit false

namespace Reg.D5.S3.Combinatorics.Graph.MutualVisibility.CompleteMobileFivePoint

open LeanInformationAudit
open _root_.CompleteMobileTransport (HasFullyCoveringTrace)
open _root_.VisibilityGeometry (PointIndex RPoint)
open _root_.VisibilityGeometry.FiveOrderTypes (GeneralPosition repPoint)
open _root_.VisibilitySourceBridge (GeometricSegment geometricSegmentGraph)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

open private rep_generalPosition
  from D5.S3.Combinatorics.Graph.MutualVisibility.CompleteMobileFivePoint.Classification

noncomputable section

private abbrev PointConfig := PointIndex → RPoint

private abbrev signature :=
  _root_.Reg.Support.SingleDependentReadout.signature PointConfig
    (fun p => Finset (GeometricSegment p)) (fun _ => Nat)

private def actual : Realization signature :=
  realize signature (fun _ _ S => S.card) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 5) (fun e => nomatch e)

private abbrev law (R : Realization signature) : Prop :=
  ∀ (p : PointConfig) (_ : Function.Injective p)
      (_ : ∀ i j k, i ≠ j → i ≠ k → j ≠ k →
        ¬ Collinear ℝ ({p i, p j, p k} : Set RPoint)),
    HasFullyCoveringTrace (Fin 4) (geometricSegmentGraph p) ∧
      (∀ k : Nat, HasFullyCoveringTrace (Fin k) (geometricSegmentGraph p) → k ≤ 4) ∧
      (∃ S : Finset (GeometricSegment p),
        @VisibilityIsoTransfer.Mobile _
          (_root_.CompleteMobileFivePoint.instDecidableEqGeometricSegment p)
          (geometricSegmentGraph p) S ∧ S.card = 4) ∧
      ∀ S : Finset (GeometricSegment p),
        @VisibilityIsoTransfer.Mobile _
          (_root_.CompleteMobileFivePoint.instDecidableEqGeometricSegment p)
          (geometricSegmentGraph p) S →
        R.readout () p S ≤ 4

private abbrev arena : Arena := ⟨signature, law⟩

private abbrev sourceScope : Prop := type_of% (@_root_.CompleteMobileFivePoint.result)

private theorem bridge : sourceScope ↔ arena.Law actual := Iff.rfl

private abbrev sample : PointConfig := repPoint 0

private theorem sample_generalPosition : GeneralPosition sample := rep_generalPosition 0

private theorem sample_mobile :
    ∃ S : Finset (GeometricSegment sample),
      @VisibilityIsoTransfer.Mobile _
        (_root_.CompleteMobileFivePoint.instDecidableEqGeometricSegment sample)
        (geometricSegmentGraph sample) S ∧ S.card = 4 :=
  (_root_.CompleteMobileFivePoint.result sample sample_generalPosition.1
    sample_generalPosition.2).2.2.1

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  obtain ⟨S, hmobile, _⟩ := sample_mobile
  have impossible := (h sample sample_generalPosition.1 sample_generalPosition.2).2.2.2 S hmobile
  exact (by decide : ¬ (5 : Nat) ≤ 4) impossible

private theorem dependence : ObservationalDependence signature actual := by
  intro i
  obtain ⟨S, _, hcard⟩ := sample_mobile
  refine ⟨sample, ∅, S, ?_⟩
  change (∅ : Finset (GeometricSegment sample)).card ≠ S.card
  rw [Finset.card_empty, hcard]
  decide

def family : Registration arena sourceScope where
  actual := actual
  bridge := bridge
  variation := ⟨bridge.mp _root_.CompleteMobileFivePoint.result, rejected, rejected_law⟩
  sensitivity :=
    _root_.Reg.Support.SingleDependentReadout.sensitivity law actual rejected rejected_law
  dependence := dependence

def registration :
    Contract.Registration.{0, 0, 1, 0, 0, 0, 0, 0, 0, 0, 0, 0}
      (@_root_.CompleteMobileFivePoint.result) (Realization signature) Unit Unit where
  unitName := `CompleteMobileFivePoint.result.__information_unit
  realizationName := `Reg.D5.S3.Combinatorics.Graph.MutualVisibility.CompleteMobileFivePoint.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ S => S.card) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.MutualVisibility.CompleteMobileFivePoint
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "arg", "body", "body", "fn", "arg"]
      stateBinder := 3
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S3.Combinatorics.Graph.MutualVisibility.CompleteMobileFivePoint
