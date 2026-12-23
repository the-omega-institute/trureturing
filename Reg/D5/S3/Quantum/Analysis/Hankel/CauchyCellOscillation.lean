import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Quantum.Analysis.Hankel.CauchyCellOscillation
import Reg.D5.S3.Quantum.Analysis.Hankel.CauchyCellEndpointProbe
import Reg.D5.S3.Quantum.Analysis.Hankel.UnitCellModulation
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

abbrev pairingArena : Arena where
  signature := phaseSignature
  Law R := ∀ {b : ℝ}, 0 < b → ∀ (φ : ℝ) (A : Cell 1 →L[ℂ] Cell 1) (m : ℂ),
    (∀ t, TraceClass.tracePairing A (unitCellProjection t) = m) →
    TraceClass.tracePairing A (R.readout () b φ) = ((aliasMass (2 * Real.pi) b φ : ℂ) - 1) * m

private theorem zero_has_wrong_pairing : ¬ pairingArena.Law phaseZero := by
  intro h
  apply zero_has_wrong_trace
  intro b hb φ
  simpa only [mul_one] using h (b := b) hb φ 1 1 unitCellProjection_trace

def pairingFamily : Registration pairingArena (type_of% @pairing_equalCellOscillation_eq) where
  actual := phaseActual
  bridge := Iff.rfl
  variation := ⟨@pairing_equalCellOscillation_eq, phaseZero, zero_has_wrong_pairing⟩
  sensitivity := SingleDependentReadout.sensitivity
    pairingArena.Law phaseActual phaseZero zero_has_wrong_pairing
  dependence := phase_dependence

def pairingAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@pairing_equalCellOscillation_eq) (Realization phaseSignature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Analysis.Hankel.CauchyCell.pairing_equalCellOscillation_eq.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.Hankel.CauchyCellOscillation.pairingFamily
  realizationSource := none
  generated := false
  arena := .source ⟨pairingArena⟩
  objectArena := .source ⟨pairingArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source pairingArena ⟨pairingFamily⟩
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
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev densitySignature : Signature :=
  SingleDependentReadout.signature ℝ (fun _ => ℝ) (fun _ => ℝ)

private def densityActual : Realization densitySignature :=
  realize densitySignature (fun _ b t => density b t) (fun e => nomatch e)

private def densityConstant : Realization densitySignature :=
  realize densitySignature (fun _ _ _ => 1) (fun e => nomatch e)

private theorem density_dependence : ObservationalDependence densitySignature densityActual := by
  intro r
  cases r
  refine ⟨1, 0, 1, ?_⟩
  change density 1 0 ≠ density 1 1
  simp only [density, lt_irrefl, if_false, zero_lt_one, if_true, div_one]
  intro heq
  linarith [Real.exp_pos (-1)]

abbrev densityArena : Arena where
  signature := densitySignature
  Law R := ∀ {b : ℝ}, 0 < b → MeasureTheory.Integrable (R.readout () b)

private theorem constant_density_not_integrable : ¬ densityArena.Law densityConstant := by
  intro h
  have hc : MeasureTheory.Integrable (fun _ : ℝ => (1 : ℝ)) :=
    h (b := 1) zero_lt_one
  have : MeasureTheory.IsFiniteMeasure (MeasureTheory.volume : MeasureTheory.Measure ℝ) :=
    (MeasureTheory.integrable_const_iff_isFiniteMeasure one_ne_zero).1 hc
  exact (MeasureTheory.measure_lt_top MeasureTheory.volume (Set.univ : Set ℝ)).ne Real.volume_univ

def densityFamily : Registration densityArena (type_of% @canonicalDensity_integrable) where
  actual := densityActual
  bridge := Iff.rfl
  variation := ⟨@canonicalDensity_integrable, densityConstant, constant_density_not_integrable⟩
  sensitivity := SingleDependentReadout.sensitivity
    densityArena.Law densityActual densityConstant constant_density_not_integrable
  dependence := density_dependence

def densityAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@canonicalDensity_integrable) (Realization densitySignature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Analysis.Hankel.CauchyCell.canonicalDensity_integrable.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.Hankel.CauchyCellOscillation.densityFamily
  realizationSource := none
  generated := false
  arena := .source ⟨densityArena⟩
  objectArena := .source ⟨densityArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source densityArena ⟨densityFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize densitySignature (fun _ b t => density b t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.Hankel.CauchyCellOscillation
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

abbrev aliasArena : Arena where
  signature := densitySignature
  Law R := ∀ {P b : ℝ}, 0 < P → 0 < b → ∀ θ : ℝ,
    Summable (fun j : ℤ => R.readout () b (θ + P * j))

private theorem constant_density_not_summable : ¬ aliasArena.Law densityConstant := by
  intro h
  have hs : Summable (fun _ : ℤ => (1 : ℝ)) := h (P := 1) (b := 1) zero_lt_one zero_lt_one 0
  have : Finite ℤ := Finite.of_summable_const zero_lt_one hs
  exact not_finite ℤ

def aliasFamily : Registration aliasArena (type_of% @aliasDensity_summable) where
  actual := densityActual
  bridge := Iff.rfl
  variation := ⟨@aliasDensity_summable, densityConstant, constant_density_not_summable⟩
  sensitivity := SingleDependentReadout.sensitivity
    aliasArena.Law densityActual densityConstant constant_density_not_summable
  dependence := density_dependence

def aliasAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@aliasDensity_summable) (Realization densitySignature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Analysis.Hankel.CauchyCell.aliasDensity_summable.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.Hankel.CauchyCellOscillation.aliasFamily
  realizationSource := none
  generated := false
  arena := .source ⟨aliasArena⟩
  objectArena := .source ⟨aliasArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source aliasArena ⟨aliasFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize densitySignature (fun _ b t => density b t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.Hankel.CauchyCellOscillation
    definition := none
    coordinates := #[1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "fn", "arg", "body", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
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

open _root_.Reg.D5.S3.Quantum.Analysis.Hankel.UnitCellModulation
  (projectionSignature projectionActual projectionZero projection_dependence)

abbrev projectionTraceArena : Arena where
  signature := projectionSignature
  Law R := ∀ t : ℝ, TraceClass.tracePairing 1 (R.readout () () t) = 1

private theorem zero_projection_wrong_trace : ¬ projectionTraceArena.Law projectionZero := by
  intro h
  have hz : TraceClass.tracePairing 1 (0 : TraceClass (Cell 1)) = 1 := h 0
  simp at hz

abbrev projectionPairingArena : Arena where
  signature := projectionSignature
  Law R := ∀ (A : Cell 1 →L[ℂ] Cell 1) (t : ℝ),
    TraceClass.tracePairing A (R.readout () () t) = ⟪unitCellWave t, A (unitCellWave t)⟫_ℂ

private theorem zero_projection_wrong_pairing : ¬ projectionPairingArena.Law projectionZero := by
  intro h
  apply zero_projection_wrong_trace
  intro t
  rw [h 1 t]
  change ⟪unitCellWave t, unitCellWave t⟫_ℂ = 1
  rw [inner_self_eq_norm_sq_to_K, unitCellWave_norm]
  norm_num

def projectionTraceFamily : Registration projectionTraceArena (type_of% @unitCellProjection_trace) where
  actual := projectionActual
  bridge := Iff.rfl
  variation := ⟨@unitCellProjection_trace, projectionZero, zero_projection_wrong_trace⟩
  sensitivity := SingleDependentReadout.sensitivity projectionTraceArena.Law projectionActual projectionZero zero_projection_wrong_trace
  dependence := projection_dependence

def projectionTraceAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@unitCellProjection_trace) (Realization projectionSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Analysis.Hankel.CauchyCell.unitCellProjection_trace.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.Hankel.CauchyCellOscillation.projectionTraceFamily
  realizationSource := none
  generated := false
  arena := .source ⟨projectionTraceArena⟩
  objectArena := .source ⟨projectionTraceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source projectionTraceArena ⟨projectionTraceFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize projectionSignature (fun _ _ t => unitCellProjection t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.Hankel.CauchyCellOscillation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

def projectionPairingFamily : Registration projectionPairingArena (type_of% @unitCellProjection_pairing) where
  actual := projectionActual
  bridge := Iff.rfl
  variation := ⟨@unitCellProjection_pairing, projectionZero, zero_projection_wrong_pairing⟩
  sensitivity := SingleDependentReadout.sensitivity projectionPairingArena.Law projectionActual projectionZero zero_projection_wrong_pairing
  dependence := projection_dependence

def projectionPairingAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@unitCellProjection_pairing) (Realization projectionSignature) Unit Unit where
  unitName := `D5.S3.Quantum.Analysis.Hankel.CauchyCell.unitCellProjection_pairing.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.Hankel.CauchyCellOscillation.projectionPairingFamily
  realizationSource := none
  generated := false
  arena := .source ⟨projectionPairingArena⟩
  objectArena := .source ⟨projectionPairingArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source projectionPairingArena ⟨projectionPairingFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize projectionSignature (fun _ _ t => unitCellProjection t) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Analysis.Hankel.CauchyCellOscillation
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


universe v

abbrev linearMapArena : Arena where
  signature := phaseSignature
  Law R := ∀ {F : Type v} [NormedAddCommGroup F] [NormedSpace ℝ F] [CompleteSpace F]
    {b : ℝ}, 0 < b → ∀ (θ : ℝ) (T : TraceClass (Cell 1) →L[ℝ] F),
      T (R.readout () b θ) =
        (2 * Real.pi) • (∑' j : ℤ, density b (θ + 2 * Real.pi * j) •
          T (unitCellProjection (θ + 2 * Real.pi * j))) -
        ∫ t, density b t • T (unitCellProjection t)

private theorem zero_has_wrong_linear_map : ¬ linearMapArena.{v}.Law phaseZero := by
  intro h
  apply zero_has_wrong_trace
  intro b hb θ
  let U : ULift.{v} ℂ ≃ₗᵢ[ℝ] ℂ := LinearIsometryEquiv.ulift ℝ ℂ
  let L : ℂ →L[ℝ] ULift.{v} ℂ := U.symm.toLinearIsometry.toContinuousLinearMap
  let T : TraceClass (Cell 1) →L[ℝ] ULift.{v} ℂ :=
    L.comp ((TraceClass.tracePairing 1).restrictScalars ℝ)
  have ha := map_equalCellOscillation hb θ T
  have hz := h (F := ULift.{v} ℂ) hb θ T
  have heq : T (equalCellOscillation b θ) = T 0 := ha.trans hz.symm
  have hc : TraceClass.tracePairing 1 (equalCellOscillation b θ) = TraceClass.tracePairing 1 0 :=
    U.symm.injective heq
  change TraceClass.tracePairing 1 (0 : TraceClass (Cell 1)) = _
  simpa only [map_zero] using hc.symm.trans (trace_equalCellOscillation_eq hb θ)

def linearMapFamily : Registration linearMapArena.{v} (type_of% @map_equalCellOscillation.{v}) where
  actual := phaseActual
  bridge := Iff.rfl
  variation := ⟨@map_equalCellOscillation.{v}, phaseZero, zero_has_wrong_linear_map.{v}⟩
  sensitivity := SingleDependentReadout.sensitivity
    linearMapArena.{v}.Law phaseActual phaseZero zero_has_wrong_linear_map.{v}
  dependence := phase_dependence

def linearMapAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@map_equalCellOscillation.{v}) (Realization phaseSignature) Unit Unit where
  unitName :=
    `D5.S3.Quantum.Analysis.Hankel.CauchyCell.map_equalCellOscillation.__information_unit
  realizationName := `Reg.D5.S3.Quantum.Analysis.Hankel.CauchyCellOscillation.linearMapFamily
  realizationSource := none
  generated := false
  arena := .source ⟨linearMapArena.{v}⟩
  objectArena := .source ⟨linearMapArena.{v}⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source linearMapArena.{v} ⟨linearMapFamily.{v}⟩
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
    coordinates := #[4]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body",
        "fn", "arg", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := some #["arg"]
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


end

end Reg.D5.S3.Quantum.Analysis.Hankel.CauchyCellOscillation
