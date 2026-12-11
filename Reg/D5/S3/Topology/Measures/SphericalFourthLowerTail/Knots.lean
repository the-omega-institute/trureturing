import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Topology.Measures.SphericalFourthLowerTail
import Reg.Support.SingleDependentReadout

open Set MeasureTheory LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Topology.Measures.SphericalFourthTail
open _root_.D5.S3.Topology.Measures.SphericalFourthStrictTail
open _root_.D5.S3.Topology.Measures.SphericalFourthLowerTail

/-! Source bindings for the spacing and mean specialization of the energy knots. -/

namespace Reg.D5.S3.Topology.Measures.SphericalFourthLowerTail.Knots

noncomputable section

abbrev knotIndexSignature := _root_.Reg.Support.SingleDependentReadout.signature
  (Σ _ : ℕ, ℝ) (fun _ => ℕ) (fun _ => ℝ)

private theorem knotIndexDependence : ObservationalDependence knotIndexSignature
    (realize knotIndexSignature (fun _ p j => lowerEnergy p.1 p.2 j) (fun e => nomatch e)) := by
  intro role
  refine ⟨⟨2, 0⟩, 0, 1, ?_⟩
  norm_num [realize, lowerEnergy]

abbrev knotThresholdSignature := _root_.Reg.Support.SingleDependentReadout.signature
  (Σ _ : ℕ, ℕ) (fun _ => ℝ) (fun _ => ℝ)

private theorem knotThresholdDependence : ObservationalDependence knotThresholdSignature
    (realize knotThresholdSignature (fun _ p t => lowerEnergy p.1 t p.2) (fun e => nomatch e)) := by
  intro role
  refine ⟨⟨2, 1⟩, 0, 1/2, ?_⟩
  norm_num [realize, lowerEnergy]

namespace knot_spacing

abbrev arena : Arena where
  signature := knotIndexSignature
  Law R := ∀ {d j : ℕ} {t : ℝ} (_hj : j + 1 < d) (_hdt : (d : ℝ) * t < 1),
    0 < R.readout () ⟨d, t⟩ (j + 1) - lowerEnergy d t j

private def rejected : Realization knotIndexSignature :=
  realize knotIndexSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have he := h (d := 2) (j := 0) (t := 0) (by decide) (by norm_num)
  norm_num [rejected, realize, lowerEnergy] at he

def family : Registration arena (type_of% @knot_spacing) where
  actual := realize knotIndexSignature (fun _ p j => lowerEnergy p.1 p.2 j) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@knot_spacing, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law _ rejected rejected_fails
  dependence := knotIndexDependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@knot_spacing) (Realization knotIndexSignature) Unit Unit where
  unitName := `D5.S3.Topology.Measures.SphericalFourthLowerTail.knot_spacing.__information_unit
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthLowerTail.Knots.knot_spacing.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize knotIndexSignature (fun _ p j => lowerEnergy p.1 p.2 j) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthLowerTail
    definition := none
    coordinates := #[0, 2]
    readouts := #[
      { path := #["body", "body", "body", "body", "body", "arg", "fn", "arg"]
        stateBinder := 0
        stateOperand := some #["arg"]
        functionOperand := false
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end knot_spacing

namespace lowerEnergy_at_mean

abbrev arena : Arena where
  signature := knotThresholdSignature
  Law R := ∀ {d j : ℕ} (_hj : j < d),
    R.readout () ⟨d, j⟩ (1 / (d : ℝ)) = 1 / (d : ℝ)

private def rejected : Realization knotThresholdSignature :=
  realize knotThresholdSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  have he := h (d := 2) (j := 1) (by decide)
  norm_num [rejected, realize] at he

def family : Registration arena (type_of% @lowerEnergy_at_mean) where
  actual := realize knotThresholdSignature (fun _ p t => lowerEnergy p.1 t p.2) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨@lowerEnergy_at_mean, rejected, rejected_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law _ rejected rejected_fails
  dependence := knotThresholdDependence

def audit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    (@lowerEnergy_at_mean) (Realization knotThresholdSignature) Unit Unit where
  unitName := `D5.S3.Topology.Measures.SphericalFourthLowerTail.lowerEnergy_at_mean.__information_unit
  realizationName := `Reg.D5.S3.Topology.Measures.SphericalFourthLowerTail.Knots.lowerEnergy_at_mean.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize knotThresholdSignature (fun _ p t => lowerEnergy p.1 t p.2) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Topology.Measures.SphericalFourthLowerTail
    definition := none
    coordinates := #[0, 1]
    readouts := #[
      { path := #["body", "body", "body", "fn", "arg"]
        stateBinder := 0
        stateOperand := some #["fn", "arg"]
        functionOperand := false
        booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end lowerEnergy_at_mean

end

end Reg.D5.S3.Topology.Measures.SphericalFourthLowerTail.Knots
