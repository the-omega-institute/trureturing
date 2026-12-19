import D5.S3.Geometry.ProbabilityTransport.PairedSignedTransport
import LeanInformationAuditInterface.Contract.Registration
import Mathlib.MeasureTheory.Measure.Dirac.Basic
import Reg.Support.SingleDependentReadout

/-! Observe the target cap for the signed profile. -/

namespace Reg.D5.S3.Geometry.ProbabilityTransport.PairedSignedTransport

open _root_.CostTransport.PairedSignedTransport
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit MeasureTheory
open scoped NNReal

universe u v

noncomputable section

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ≥0) (fun _ => ℝ≥0)

private def actual : Realization signature :=
  realize signature (fun _ _ cap => cap) (fun anchor => nomatch anchor)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun anchor => nomatch anchor)

private abbrev arena : Arena where
  signature := signature
  Law O := ∀ {X : Type u} {Y : Type v}
    [MeasurableSpace X] [MeasurableSpace Y] (π : Measure (X × Y))
    (P : Measure X) (Q : Measure Y) [IsFiniteMeasure P]
    (_ : CostTransport.IsCoupling π P Q) (h : X → ℝ) (_ : AEMeasurable h P)
    (Δ : ℝ≥0) (_ : ∀ᵐ x ∂P, |h x| ≤ Δ),
    ∃ k : Y → ℝ, Measurable k ∧ (∀ᵐ y ∂Q, |k y| ≤ (O.readout () () Δ : ℝ)) ∧
      (∫ y, k y ∂Q) = (∫ x, h x ∂P) ∧
      (∫ y, max (k y) 0 ∂Q) ≤ (∫ x, max (h x) 0 ∂P) ∧
      (∫ y, max (-k y) 0 ∂Q) ≤ (∫ x, max (-h x) 0 ∂P) ∧
      (∀ g : Y → ℝ, Integrable g Q →
        (∫ y, k y * g y ∂Q) = ∫ z : X × Y, h z.1 * g z.2 ∂π) ∧
      ∀ (f : X → ℝ) (g : Y → ℝ), Integrable f P → Integrable g Q →
        |(∫ x, h x * f x ∂P) - ∫ y, k y * g y ∂Q| ≤
          ∫ z : X × Y, |h z.1| * |f z.1 - g z.2| ∂π

private theorem rejected_law : ¬ (arena.{u,v}).Law rejected := by
  intro law
  letI : MeasurableSpace (ULift.{u} Unit) := ⊤
  letI : MeasurableSpace (ULift.{v} Bool) := ⊤
  letI : MeasurableSingletonClass (ULift.{v} Bool) := ⟨fun _ => trivial⟩
  let x : ULift.{u} Unit := ULift.up ()
  let y : ULift.{v} Bool := ULift.up false
  let P := Measure.dirac x
  let Q := Measure.dirac y
  let π := Measure.dirac (x, y)
  have hc : CostTransport.IsCoupling π P Q :=
    ⟨Measure.map_dirac' measurable_fst _, Measure.map_dirac' measurable_snd _⟩
  obtain ⟨k, _, hcap, hmean, _, _, _, _⟩ :=
    law π P Q hc (fun _ => 1) measurable_const.aemeasurable 1
      (Filter.Eventually.of_forall fun _ => by norm_num)
  change ∀ᵐ z ∂Measure.dirac y, |k z| ≤ (0 : ℝ) at hcap
  have hcap' : |k y| ≤ 0 := by simpa [ae_dirac_eq] using hcap
  have hk0 := abs_eq_zero.mp (le_antisymm hcap' (abs_nonneg _))
  change (∫ z, k z ∂Measure.dirac y) = ∫ _ : ULift.{u} Unit, (1 : ℝ) ∂P at hmean
  haveI : IsProbabilityMeasure P := Measure.dirac.isProbabilityMeasure
  rw [integral_dirac, integral_const, probReal_univ,
    one_smul, hk0] at hmean
  exact zero_ne_one hmean

def sourceRegistration : Registration arena.{u,v}
    (type_of% (@exists_paired_signed_transport.{u,v})) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@exists_paired_signed_transport.{u,v}, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    (arena.{u,v}).Law actual rejected rejected_law
  dependence := by
    intro role
    exact ⟨(), 0, 1, zero_ne_one⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@exists_paired_signed_transport.{u,v}) (Realization signature) Unit Unit where
  unitName := `CostTransport.PairedSignedTransport.exists_paired_signed_transport.audit
  realizationName := `Reg.D5.S3.Geometry.ProbabilityTransport.PairedSignedTransport.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena.{u,v}⟩
  objectArena := .source ⟨arena.{u,v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena.{u,v} ⟨sourceRegistration.{u,v}⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ cap => cap) (fun anchor => nomatch anchor))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Geometry.ProbabilityTransport.PairedSignedTransport
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body",
        "body", "body", "body", "body", "body", "body",
        "arg", "body", "arg", "fn", "arg", "fn", "arg", "body", "arg", "arg"]
      stateBinder := 11
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Geometry.ProbabilityTransport.PairedSignedTransport
