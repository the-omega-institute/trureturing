import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Geometry.ProbabilityTransport.OrderedTransferCost
import Reg.Support.DependentFamily
import Reg.Support.SingleDependentReadout

/-! The coefficient of the combined excess integral is the observed mass. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.OrderedTransferCost

open _root_.CostTransport
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory
open scoped ENNReal NNReal

noncomputable section

@[reducible] def signature : Signature where
  Params := Unit
  State _ := ℝ≥0
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output _ _ := ℝ≥0
  Anchor := Empty
  finiteAnchor := inferInstance

def actual : Realization signature :=
  realize signature (fun _ _ s => s) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

@[reducible] def arena : Arena where
  signature := signature
  Law O := ∀ (C L H : Measure ℝ) [IsFiniteMeasure C] [IsProbabilityMeasure L]
      [IsProbabilityMeasure H] (m : ℝ≥0) (c : ℝ),
    (∀ᵐ x ∂L, x ≤ c) → (∀ᵐ y ∂H, c ≤ y) →
    wassersteinCostCoupling (fun x y : ℝ => |x - y|) (C + m • L) (C + m • H) =
      (O.readout () () m : ℝ≥0∞) * ((∫⁻ x, ENNReal.ofReal (c - x) ∂L) +
        ∫⁻ y, ENNReal.ofReal (y - c) ∂H)

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have hL : ∀ᵐ x ∂Measure.dirac (1 : ℝ), x ≤ 1 := by rw [ae_dirac_eq]; norm_num
  have hH : ∀ᵐ y ∂Measure.dirac (3 : ℝ), (1 : ℝ) ≤ y := by rw [ae_dirac_eq]; norm_num
  have hbad := h 0 (Measure.dirac 1) (Measure.dirac 3) 1 1 hL hH
  have htrue := ordered_transfer_cost 0 (Measure.dirac 1) (Measure.dirac 3) 1 1 hL hH
  dsimp [rejected, realize, signature] at hbad
  rw [htrue, lintegral_dirac, lintegral_dirac] at hbad
  norm_num at hbad

private theorem dependence : ObservationalDependence signature actual := by
  intro role
  exact ⟨(), 0, 1, zero_ne_one⟩

def sourceRegistration : Registration arena (type_of% (@ordered_transfer_cost)) where
  actual := realize signature (fun _ _ s => s) (fun e => nomatch e)
  bridge := Iff.rfl
  variation := ⟨ordered_transfer_cost, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity arena.Law actual
    rejected rejected_law
  dependence := dependence

def registration_1 :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ordered_transfer_cost) (Realization signature) Unit Unit where
  unitName := `CostTransport.ordered_transfer_cost.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.OrderedTransferCost.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ s => s) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.OrderedTransferCost
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "arg", "fn", "arg", "arg"]
      stateBinder := 6
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.OrderedTransferCost
