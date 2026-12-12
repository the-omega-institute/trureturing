import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Analysis.Hankel.CauchyCellOscillation
import Reg.D5.S3.Quantum.Analysis.Hankel.CauchyCellEndpointProbe
import Reg.Support.SingleDependentReadout

/-! The signed phase field is observed through the full-cell trace. -/

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Analysis.Hankel
open _root_.D5.S3.Quantum.Analysis.Hankel.CauchyCell
open _root_.Reg.Support LeanInformationAudit InnerProductSpace

namespace Reg.D5.S3.Quantum.Analysis.Hankel.CauchyCellOscillation

set_option autoImplicit false

noncomputable section

open _root_.Reg.D5.S3.Quantum.Analysis.Hankel.CauchyCellEndpointProbe
  (phaseSignature phaseActual phaseZero phase_one_ne_two phase_dependence)

abbrev traceArena : Arena where
  signature := phaseSignature
  Law R := ∀ {b : ℝ}, 0 < b → ∀ φ : ℝ,
    TraceClass.tracePairing 1 (R.readout () b φ) = (aliasMass (2 * Real.pi) b φ : ℂ) - 1

private theorem zero_has_wrong_trace : ¬ traceArena.Law phaseZero := by
  intro h
  have heq (φ : ℝ) : aliasMass (2 * Real.pi) 1 φ = 1 := by
    have ht := h (b := 1) zero_lt_one φ
    change TraceClass.tracePairing 1 0 = (aliasMass (2 * Real.pi) 1 φ : ℂ) - 1 at ht
    rw [map_zero] at ht
    exact Complex.ofReal_injective (sub_eq_zero.mp ht.symm)
  exact phase_one_ne_two ((heq 1).trans (heq 2).symm)

def traceFamily : Registration traceArena (type_of% @trace_equalCellOscillation_eq) where
  actual := phaseActual
  bridge := Iff.rfl
  variation := ⟨@trace_equalCellOscillation_eq, phaseZero, zero_has_wrong_trace⟩
  sensitivity := SingleDependentReadout.sensitivity
    traceArena.Law phaseActual phaseZero zero_has_wrong_trace
  dependence := phase_dependence

def traceAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@trace_equalCellOscillation_eq) (Realization phaseSignature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Analysis.Hankel.CauchyCell.trace_equalCellOscillation_eq.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.Hankel.CauchyCellOscillation.traceFamily
  realizationSource := none
  generated := false
  arena := .source ⟨traceArena⟩
  objectArena := .source ⟨traceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source traceArena ⟨traceFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize phaseSignature (fun _ b φ => equalCellOscillation b φ)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.Hankel.CauchyCellOscillation
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev selfAdjointArena : Arena where
  signature := phaseSignature
  Law R := ∀ {b : ℝ}, 0 < b → ∀ φ : ℝ, IsSelfAdjoint (R.readout () b φ).1

private def imaginaryProjection : TraceClass (Cell 1) := Complex.I • unitCellProjection 0

private def imaginaryConstant : Realization phaseSignature :=
  realize phaseSignature (fun _ _ _ => imaginaryProjection) (fun e => nomatch e)

private theorem imaginary_not_selfAdjoint : ¬ selfAdjointArena.Law imaginaryConstant := by
  intro h
  have ha : IsSelfAdjoint imaginaryProjection.1 := h (b := 1) zero_lt_one 0
  have ht : TraceClass.tracePairing 1 imaginaryProjection = Complex.I := by
    unfold imaginaryProjection
    rw [map_smul, unitCellProjection_trace, smul_eq_mul, mul_one]
  let P := InnerProductSpace.rankOne ℂ (unitCellWave 0) (unitCellWave 0)
  have hs : star P = P := by
    unfold P
    rw [ContinuousLinearMap.star_eq_adjoint, adjoint_rankOne]
  have hz : (-Complex.I) • P = Complex.I • P := by
    have hw := ha.star_eq
    change star (Complex.I • P) = Complex.I • P at hw
    simpa [star_smul, hs] using hw
  have he : -imaginaryProjection = imaginaryProjection := by
    apply Subtype.ext
    change -(Complex.I • P) = Complex.I • P
    simpa only [neg_smul] using hz
  have hh := congrArg (TraceClass.tracePairing 1) he
  rw [map_neg, ht] at hh
  have hi := congrArg Complex.im hh
  norm_num at hi

def selfAdjointFamily :
    Registration selfAdjointArena (type_of% @equalCellOscillation_selfAdjoint) where
  actual := phaseActual
  bridge := Iff.rfl
  variation := ⟨@equalCellOscillation_selfAdjoint, imaginaryConstant, imaginary_not_selfAdjoint⟩
  sensitivity := SingleDependentReadout.sensitivity
    selfAdjointArena.Law phaseActual imaginaryConstant imaginary_not_selfAdjoint
  dependence := phase_dependence

def selfAdjointAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@equalCellOscillation_selfAdjoint) (Realization phaseSignature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Analysis.Hankel.CauchyCell.equalCellOscillation_selfAdjoint.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.Hankel.CauchyCellOscillation.selfAdjointFamily
  realizationSource := none
  generated := false
  arena := .source ⟨selfAdjointArena⟩
  objectArena := .source ⟨selfAdjointArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source selfAdjointArena ⟨selfAdjointFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize phaseSignature (fun _ b φ => equalCellOscillation b φ)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.Hankel.CauchyCellOscillation
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Analysis.Hankel.CauchyCellOscillation
