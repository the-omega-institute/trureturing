import D5.S3.Analytic.ShiftedXiPoisson.NymanCubicGapDefect
import LeanInformationAuditInterface.Contract.Registration
import Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth
import Reg.Support.SingleDependentReadout

/-! Dependent readouts for the cubic gap mass and the integrated quartic estimate. -/

set_option autoImplicit false

open LeanInformationAudit
open MeasureTheory ProbabilityTheory Set
open scoped BigOperators

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanCubicGapDefect

open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanCubicGapDefect
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth
  (depthRemainder depthRemainderMass depthQuadraticDefect)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanQuantitativeGapError
  (gapDefect cauchyTail cauchyTail_mass)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanMultipleGapCompensation (nodeFactor)
open _root_.D5.S3.Geometry.AlphaGeometry.PositiveSimplexGeometryAndMixing (chart)
open _root_.D5.S3.Quantum.Measurement.ConditionalSubentropyGuessingBound (simplexCoords)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private theorem mass_zero : cubicGapMass (fun _ : Fin 1 => 0) = 0 := by
  have h := cubicGapMass_bound (fun _ : Fin 1 => 0)
  simp only [Finset.sum_const_zero, zero_pow (by decide : (2 : ℕ) ≠ 0), mul_zero, zero_mul] at h
  exact le_antisymm h.2 h.1

private theorem mass_one : cubicGapMass (fun _ : Fin 1 => 1) = 2 := by
  unfold cubicGapMass
  change (4 / Real.pi) * (∫ u in Ioi (0 : ℝ),
    (∑ _ : Fin 1, (1 : ℝ) ^ 2) - gapDefect (fun _ : Fin 1 => 1) u * u ^ 2) = 2
  have he : (∫ u in Ioi (0 : ℝ),
      (∑ _ : Fin 1, (1 : ℝ) ^ 2) - gapDefect (fun _ : Fin 1 => 1) u * u ^ 2) =
        ∫ u in Ioi (0 : ℝ), cauchyTail 1 u := by
    apply setIntegral_congr_fun measurableSet_Ioi
    intro u _
    simp [gapDefect, nodeFactor, cauchyTail]
    field_simp
    ring
  rw [he, cauchyTail_mass, abs_one]
  field_simp [Real.pi_ne_zero]
  norm_num

private abbrev massSignature (count : ℕ → ℕ) : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature ℕ (fun n => Fin (count n) → ℝ)
    (fun _ => ℝ)

private def mass (count : ℕ → ℕ) : Realization (massSignature count) :=
  realize (massSignature count) (fun _ _ p => cubicGapMass p) (fun e => nomatch e)

private def negativeMass (count : ℕ → ℕ) : Realization (massSignature count) :=
  realize (massSignature count) (fun _ _ _ => -1) (fun e => nomatch e)

private theorem mass_dependence (count : ℕ → ℕ) (n : ℕ) (hn : count n = 1) :
    ObservationalDependence (massSignature count) (mass count) := by
  intro _
  refine ⟨n, (fun _ => 0), (fun _ => 1), fun h => ?_⟩
  change cubicGapMass (fun _ : Fin (count n) => 0) =
    cubicGapMass (fun _ : Fin (count n) => 1) at h
  rw [show count n = 1 from hn] at h
  rw [mass_zero, mass_one] at h
  norm_num at h

private def fractionalArena : Arena where
  signature := massSignature Nat.succ
  Law R := ∀ n : ℕ,
    let M := R.readout () n
    ∀ p : Fin (n + 1) → ℝ, M p = (8 / (3 * √Real.pi)) *
      ∫ x : Fin (n + 1) → ℝ, (∑ i, (p i) ^ 2 * x i) ^ (3 / 2 : ℝ)
        ∂Measure.pi (fun _ : Fin (n + 1) => expMeasure 1)

private theorem fractional_negative_rejected : ¬ fractionalArena.Law (negativeMass Nat.succ) := by
  intro h
  have hbad := h 0 (fun _ => 0)
  change (-1 : ℝ) = _ at hbad
  have hactual := cubicGapMass_eq_fractional_moment 0 (fun _ => 0)
  rw [mass_zero] at hactual
  linarith only [hbad, hactual]

def fractionalFamily : Registration fractionalArena (type_of% @cubicGapMass_eq_fractional_moment)
    where
  actual := mass Nat.succ
  bridge := Iff.rfl
  variation := ⟨@cubicGapMass_eq_fractional_moment, negativeMass Nat.succ,
    fractional_negative_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity fractionalArena.Law
    (mass Nat.succ) (negativeMass Nat.succ) fractional_negative_rejected
  dependence := mass_dependence Nat.succ 0 rfl

def fractionalAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cubicGapMass_eq_fractional_moment) (Realization (massSignature Nat.succ)) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanCubicGapDefect.fractionalAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanCubicGapDefect.fractionalFamily
  realizationSource := none
  generated := false
  arena := .source ⟨fractionalArena⟩
  objectArena := .source ⟨fractionalArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source fractionalArena ⟨fractionalFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (massSignature Nat.succ) (mass Nat.succ).readout (mass Nat.succ).anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanCubicGapDefect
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

private def simplexArena : Arena where
  signature := massSignature Nat.succ
  Law R := ∀ n : ℕ,
    let M := R.readout () n
    ∀ p : Fin (n + 1) → ℝ, M p = 2 * ∫ w in simplexCoords (n + 1),
      iteratedDeriv n (fun t : ℝ => (max t 0) ^ ((n : ℝ) + 3 / 2))
        (∑ i, (p i) ^ 2 * (chart (n := n + 1)) w i)

private theorem simplex_negative_rejected : ¬ simplexArena.Law (negativeMass Nat.succ) := by
  intro h
  have hbad := h 0 (fun _ => 0)
  change (-1 : ℝ) = _ at hbad
  have hactual := cubicGapMass_eq_simplex_integral 0 (fun _ => 0)
  rw [mass_zero] at hactual
  linarith only [hbad, hactual]

def simplexFamily : Registration simplexArena (type_of% @cubicGapMass_eq_simplex_integral) where
  actual := mass Nat.succ
  bridge := Iff.rfl
  variation := ⟨@cubicGapMass_eq_simplex_integral, negativeMass Nat.succ, simplex_negative_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity simplexArena.Law
    (mass Nat.succ) (negativeMass Nat.succ) simplex_negative_rejected
  dependence := mass_dependence Nat.succ 0 rfl

def simplexAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cubicGapMass_eq_simplex_integral) (Realization (massSignature Nat.succ)) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanCubicGapDefect.simplexAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanCubicGapDefect.simplexFamily
  realizationSource := none
  generated := false
  arena := .source ⟨simplexArena⟩
  objectArena := .source ⟨simplexArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source simplexArena ⟨simplexFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (massSignature Nat.succ) (mass Nat.succ).readout (mass Nat.succ).anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanCubicGapDefect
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

private def boundArena : Arena where
  signature := massSignature id
  Law R := ∀ {L : ℕ},
    let M := R.readout () L
    ∀ p : Fin L → ℝ,
      let S := ∑ i, (p i) ^ 2
      0 ≤ M p ∧ M p ≤ 2 * S * √S

private theorem bound_negative_rejected : ¬ boundArena.Law (negativeMass id) := by
  intro h
  have hbad := (h (L := 1) (fun _ => 0)).1
  change 0 ≤ (-1 : ℝ) at hbad
  norm_num at hbad

def boundFamily : Registration boundArena (type_of% @cubicGapMass_bound) where
  actual := mass id
  bridge := Iff.rfl
  variation := ⟨@cubicGapMass_bound, negativeMass id, bound_negative_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity boundArena.Law
    (mass id) (negativeMass id) bound_negative_rejected
  dependence := mass_dependence id 1 rfl

def boundAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cubicGapMass_bound) (Realization (massSignature id)) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanCubicGapDefect.boundAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanCubicGapDefect.boundFamily
  realizationSource := none
  generated := false
  arena := .source ⟨boundArena⟩
  objectArena := .source ⟨boundArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source boundArena ⟨boundFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (massSignature id) (mass id).readout (mass id).anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanCubicGapDefect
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

private abbrev remainderSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ)
    (fun _ => ℕ → ℝ → ℝ)

private def remainderMass : Realization remainderSignature :=
  realize remainderSignature (fun _ _ m => depthRemainderMass m) (fun e => nomatch e)

private def negativeRemainderMass : Realization remainderSignature :=
  realize remainderSignature (fun _ _ _ _ _ => -1) (fun e => nomatch e)

private def quarticArena : Arena where
  signature := remainderSignature
  Law R := ∀ m : ℕ,
    let J := R.readout () () m
    ∀ (n : ℕ) {a : ℝ}, 0 < a → ∀ p : Fin (n + 1) → ℝ,
      let S := ∑ i, (p i) ^ 2
      let E := depthRemainder m (n + 2) a 0 * cubicGapMass p -
        (J (n + 2) a * S - depthQuadraticDefect m a p)
      0 ≤ E ∧ E ≤ J (n + 3) a * S ^ 2

private theorem negative_remainder_rejected : ¬ quarticArena.Law negativeRemainderMass := by
  intro h
  let p : Fin 1 → ℝ := fun _ => 1
  let S := ∑ i, (p i) ^ 2
  let E := depthRemainder 0 2 1 0 * cubicGapMass p -
    ((-1 : ℝ) * S - depthQuadraticDefect 0 1 p)
  obtain ⟨hlo, hhi⟩ := h 0 0 (a := 1) (by norm_num) p
  change 0 ≤ E at hlo
  change E ≤ (-1 : ℝ) * S ^ 2 at hhi
  have hneg : (-1 : ℝ) * S ^ 2 = -1 := by norm_num [S, p]
  rw [hneg] at hhi
  linarith only [hlo, hhi]

open _root_.Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth
  renaming boundFamily → quadraticBoundFamily

def quarticFamily : Registration quarticArena (type_of% @cubic_quartic_bound) where
  actual := remainderMass
  bridge := Iff.rfl
  variation := ⟨@cubic_quartic_bound, negativeRemainderMass, negative_remainder_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity quarticArena.Law
    remainderMass negativeRemainderMass negative_remainder_rejected
  dependence := quadraticBoundFamily.dependence

def quarticAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@cubic_quartic_bound) (Realization (remainderSignature)) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanCubicGapDefect.quarticAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanCubicGapDefect.quarticFamily
  realizationSource := none
  generated := false
  arena := .source ⟨quarticArena⟩
  objectArena := .source ⟨quarticArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source quarticArena ⟨quarticFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize (remainderSignature) (remainderMass).readout (remainderMass).anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanCubicGapDefect
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "value"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanCubicGapDefect
