import D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexGapMass
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! The simplex formula with a single dependent readout indexed by gap count. -/

set_option autoImplicit false

open LeanInformationAudit

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexGapMass

open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexGapMass
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanQuantitativeGapError
  (gapDefectMass gap_defect_mass_properties)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Quantum.Measurement.ConditionalSubentropyGuessingBound (simplexCoords)
open _root_.D5.S3.Geometry.AlphaGeometry.PositiveSimplexGeometryAndMixing (chart)
open MeasureTheory

private abbrev massSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun r => Fin (r + 1) → ℝ)
    (fun _ => ℝ)

private def mass : Realization massSignature :=
  realize massSignature (fun _ _ p => gapDefectMass p) (fun e => nomatch e)

private def negativeMass : Realization massSignature :=
  realize massSignature (fun _ _ _ => -1) (fun e => nomatch e)

private theorem mass_dependence : ObservationalDependence massSignature mass := by
  intro _
  refine ⟨0, (fun _ => 0), (fun _ => 1), fun h => ?_⟩
  change gapDefectMass (fun _ : Fin (1) => (0 : ℝ)) =
    gapDefectMass (fun _ => 1) at h
  have hzero : gapDefectMass (fun _ : Fin (1) => (0 : ℝ)) ≤ 0 := by
    simpa using (gap_defect_mass_properties 0 (fun _ => 0)).2.2.1
  have hone : 1 ≤ gapDefectMass (fun _ : Fin (1) => (1 : ℝ)) := by
    simpa using (gap_defect_mass_properties 0 (fun _ => 1)).2.1 0
  linarith


private def simplexArena : Arena where
  signature := massSignature
  Law R := ∀ n : ℕ,
    let M := R.readout () n
    ∀ p : Fin (n + 1) → ℝ, M p =
      ∫ w in simplexCoords (n + 1),
        iteratedDeriv n (fun t : ℝ => (max t 0) ^ ((n : ℝ) + 1 / 2))
          (∑ i, (p i)^2 * (chart (n := n + 1)) w i)

private theorem simplex_negative_rejected : ¬ simplexArena.Law negativeMass := by
  intro h
  have hn := h 0 (fun _ => 0)
  change (-1 : ℝ) = _ at hn
  simp [iteratedDeriv_zero, Real.zero_rpow] at hn

def simplexFamily : Registration simplexArena (type_of% @mass_eq_simplex_integral) where
  actual := mass
  bridge := Iff.rfl
  variation := ⟨@mass_eq_simplex_integral, negativeMass, simplex_negative_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity simplexArena.Law
    (mass) (negativeMass) simplex_negative_rejected
  dependence := mass_dependence

def simplexAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@mass_eq_simplex_integral) (Realization massSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexGapMass.simplexAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexGapMass.simplexFamily
  realizationSource := none
  generated := false
  arena := .source ⟨simplexArena⟩
  objectArena := .source ⟨simplexArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source simplexArena ⟨simplexFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize massSignature (mass).readout (mass).anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexGapMass
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

open Set ProbabilityTheory
open scoped BigOperators
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanQuantitativeGapError (gapDefect)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanMultipleGapCompensation (nodeFactor)

private abbrev scalarSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def scalarMoment : Realization scalarSignature :=
  realize scalarSignature (fun _ _ y => √(Real.pi * y)) (fun e => nomatch e)

private def negativeScalar : Realization scalarSignature :=
  realize scalarSignature (fun _ _ _ => -1) (fun e => nomatch e)

private def scalarArena : Arena where
  signature := scalarSignature
  Law R :=
    let M := R.readout () ()
    ∀ (y : ℝ), 0 ≤ y → (∫ u : ℝ in Ioi 0, (1 - Real.exp (-y / u ^ 2))) = M y

private theorem negative_scalar_rejected : ¬ scalarArena.Law negativeScalar := by
  intro h
  have he := h 0 le_rfl
  change (∫ u : ℝ in Ioi 0, (1 - Real.exp (-0 / u ^ 2))) = (-1 : ℝ) at he
  norm_num at he

def scalarFamily : Registration scalarArena (type_of% @integral_deficit) where
  actual := scalarMoment
  bridge := Iff.rfl
  variation := ⟨@integral_deficit, negativeScalar, negative_scalar_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity scalarArena.Law
    scalarMoment negativeScalar negative_scalar_rejected
  dependence := by
    intro _
    refine ⟨(), (0 : ℝ), (1 : ℝ), fun h => ?_⟩
    change √(Real.pi * 0) = √(Real.pi * 1) at h
    simp only [mul_zero, mul_one, Real.sqrt_zero] at h
    exact (Real.sqrt_pos.2 Real.pi_pos).ne' h.symm

def scalarAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@integral_deficit) (Realization scalarSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexGapMass.scalarAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexGapMass.scalarFamily
  realizationSource := none
  generated := false
  arena := .source ⟨scalarArena⟩
  objectArena := .source ⟨scalarArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source scalarArena ⟨scalarFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize scalarSignature scalarMoment.readout scalarMoment.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexGapMass
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev laplaceSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun n => Fin (n + 1) → ℝ)
    (fun _ => ℝ → ℝ)

private def laplaceDeficit : Realization laplaceSignature :=
  realize laplaceSignature (fun _ _ p => gapDefect p) (fun e => nomatch e)

private def negativeLaplace : Realization laplaceSignature :=
  realize laplaceSignature (fun _ _ _ _ => -1) (fun e => nomatch e)

private def laplaceArena : Arena where
  signature := laplaceSignature
  Law R := ∀ n : ℕ,
    let M := R.readout () n
    ∀ (p : Fin (n + 1) → ℝ) {u : ℝ}, 0 < u →
      (∫ x : Fin (n + 1) → ℝ, (1 - Real.exp (-(∑ i, (p i) ^ 2 * x i) / u ^ 2))
        ∂Measure.pi (fun _ : Fin (n + 1) => expMeasure 1)) = M p u

private theorem negative_laplace_rejected : ¬ laplaceArena.Law negativeLaplace := by
  intro h
  have he := h 0 (fun _ => 0) (u := 1) zero_lt_one
  change (∫ x : Fin 1 → ℝ, (1 - Real.exp (-(∑ i, (0 : ℝ) ^ 2 * x i) / 1 ^ 2))
    ∂Measure.pi (fun _ : Fin 1 => expMeasure 1)) = (-1 : ℝ) at he
  norm_num at he

def laplaceFamily : Registration laplaceArena (type_of% @weighted_exp_deficit) where
  actual := laplaceDeficit
  bridge := Iff.rfl
  variation := ⟨@weighted_exp_deficit, negativeLaplace, negative_laplace_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity laplaceArena.Law
    laplaceDeficit negativeLaplace negative_laplace_rejected
  dependence := by
    intro _
    refine ⟨(0 : ℕ), (fun _ : Fin 1 => (0 : ℝ)), (fun _ : Fin 1 => (1 : ℝ)), fun h => ?_⟩
    have hu := congrFun h 1
    change gapDefect (fun _ : Fin 1 => 0) 1 = gapDefect (fun _ : Fin 1 => 1) 1 at hu
    norm_num [gapDefect, nodeFactor] at hu

def laplaceAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_exp_deficit) (Realization laplaceSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexGapMass.laplaceAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexGapMass.laplaceFamily
  realizationSource := none
  generated := false
  arena := .source ⟨laplaceArena⟩
  objectArena := .source ⟨laplaceArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source laplaceArena ⟨laplaceFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize laplaceSignature laplaceDeficit.readout laplaceDeficit.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexGapMass
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private abbrev derivativeSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℝ) (fun _ => ℝ → ℝ)

private def derivative : Realization derivativeSignature :=
  realize derivativeSignature
    (fun _ n q => iteratedDeriv n (fun t : ℝ => (max t 0) ^ ((n : ℝ) + q))) (fun e => nomatch e)

private def zeroDerivative : Realization derivativeSignature :=
  realize derivativeSignature (fun _ _ _ _ => 0) (fun e => nomatch e)

private def derivativeArena : Arena where
  signature := derivativeSignature
  Law R := ∀ n : ℕ,
    let D := R.readout () n
    ∀ {q : ℝ}, 0 < q → D q =
      fun t => (Real.Gamma ((n : ℝ) + q + 1) / Real.Gamma (q + 1)) * (max t 0) ^ q

private theorem zero_derivative_rejected : ¬ derivativeArena.Law zeroDerivative := by
  intro h
  have hb := congrFun (h 0 (q := 1) zero_lt_one) 1
  have ha := congrFun (iteratedDeriv_clamped_rpow_add 0 (q := 1) zero_lt_one) 1
  change (0 : ℝ) = _ at hb
  rw [← ha] at hb
  norm_num [iteratedDeriv_zero] at hb

def derivativeFamily : Registration derivativeArena (type_of% @iteratedDeriv_clamped_rpow_add)
    where
  actual := derivative
  bridge := Iff.rfl
  variation := ⟨@iteratedDeriv_clamped_rpow_add, zeroDerivative, zero_derivative_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity derivativeArena.Law
    derivative zeroDerivative zero_derivative_rejected
  dependence := by
    intro _
    refine ⟨(0 : ℕ), (1 : ℝ), (2 : ℝ), fun h => ?_⟩
    have ht := congrFun h 2
    change (iteratedDeriv 0 (fun t : ℝ => (max t 0) ^ ((0 : ℕ) + (1 : ℝ)))) 2 =
      (iteratedDeriv 0 (fun t : ℝ => (max t 0) ^ ((0 : ℕ) + (2 : ℝ)))) 2 at ht
    norm_num [iteratedDeriv_zero, Real.rpow_two] at ht

def derivativeAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@iteratedDeriv_clamped_rpow_add) (Realization derivativeSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexGapMass.derivativeAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexGapMass.derivativeFamily
  realizationSource := none
  generated := false
  arena := .source ⟨derivativeArena⟩
  objectArena := .source ⟨derivativeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source derivativeArena ⟨derivativeFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize derivativeSignature derivative.readout derivative.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexGapMass
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]


open _root_.D5.S3.Quantum.Measurement.ConditionalSubentropyGuessingBound
  (simplexMeasure simplexMeasure_probability normalizedGammaMeasure_probability)

private abbrev radialSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature
    (Σ n : ℕ, Fin (n + 1) → ℝ) (fun _ => ℝ → ℝ) (fun _ => ℝ)

private def simplexAverage : Realization radialSignature :=
  realize radialSignature (fun _ p profile =>
    ∫ w, profile (∑ i, p.2 i * (chart (n := p.1 + 1)) w i) ∂simplexMeasure (p.1 + 1))
    (fun e => nomatch e)

private def negativeAverage : Realization radialSignature :=
  realize radialSignature (fun _ _ _ => -1) (fun e => nomatch e)

private def radialArena : Arena where
  signature := radialSignature
  Law R := ∀ (n : ℕ) (a : Fin (n + 1) → ℝ),
    ∀ (profile radial : ℝ → ℝ), Continuous profile → Continuous radial →
      (∀ t > 0, ∀ z, profile (t * z) = radial t * profile z) →
      (∫ x : Fin (n + 1) → ℝ, profile (∑ i, a i * x i)
        ∂Measure.pi (fun _ : Fin (n + 1) => expMeasure 1)) =
        (∫ t : ℝ, radial t ∂gammaMeasure (n + 1) 1) * R.readout () ⟨n, a⟩ profile

private theorem negative_average_rejected : ¬ radialArena.Law negativeAverage := by
  let _ : IsProbabilityMeasure (gammaMeasure 1 1) := by
    simpa using normalizedGammaMeasure_probability 0
  intro h
  have he := h 0 (fun _ => 0) (fun _ => 0) (fun _ => 1) continuous_const continuous_const
    (fun _ _ _ => by simp)
  change (∫ _ : Fin 1 → ℝ, (0 : ℝ) ∂Measure.pi (fun _ : Fin 1 => expMeasure 1)) =
    (∫ _ : ℝ, (1 : ℝ) ∂gammaMeasure ((↑(0 : ℕ) : ℝ) + 1) 1) * (-1) at he
  norm_num [integral_const, Measure.real] at he

def radialFamily : Registration radialArena (type_of% @weighted_exponential_integral_factorization)
    where
  actual := simplexAverage
  bridge := Iff.rfl
  variation := ⟨@weighted_exponential_integral_factorization, negativeAverage,
    negative_average_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity radialArena.Law
    simplexAverage negativeAverage negative_average_rejected
  dependence := by
    let _ := simplexMeasure_probability 0
    intro _
    let p : Σ n : ℕ, Fin (n + 1) → ℝ := ⟨0, fun _ => 0⟩
    refine ⟨p, (fun _ : ℝ => (0 : ℝ)), (fun _ : ℝ => (1 : ℝ)), fun h => ?_⟩
    change (∫ _ : Fin 0 → ℝ, (0 : ℝ) ∂simplexMeasure 1) =
      (∫ _ : Fin 0 → ℝ, (1 : ℝ) ∂simplexMeasure 1) at h
    norm_num at h

def radialAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@weighted_exponential_integral_factorization) (Realization radialSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexGapMass.radialAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexGapMass.radialFamily
  realizationSource := none
  generated := false
  arena := .source ⟨radialArena⟩
  objectArena := .source ⟨radialArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source radialArena ⟨radialFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize radialSignature simplexAverage.readout simplexAverage.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexGapMass
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "arg", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanSimplexGapMass
