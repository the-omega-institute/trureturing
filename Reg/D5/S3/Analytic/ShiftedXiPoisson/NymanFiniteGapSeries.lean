import D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapSeries
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Dependent readout of the degree-ordered finite-gap coefficients. -/

set_option autoImplicit false

open LeanInformationAudit Filter
open scoped Topology

noncomputable section

namespace Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapSeries

open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapSeries
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanHigherGapCorrections (higherRemainderMass)
open _root_.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapMovingDepth (depthWeightedMass)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

private abbrev seriesSignature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℕ, Σ _ : ℕ, ℝ)
    (fun inputs => Fin (inputs.2.1 + 1) → ℝ) (fun _ => ℕ → ℝ)

private def coefficientReadout : Realization seriesSignature :=
  realize seriesSignature (fun _ inputs p => finiteGapSeriesTerm inputs.1 inputs.2.1 inputs.2.2 p)
    (fun e => nomatch e)

private def constantCoefficientReadout : Realization seriesSignature :=
  realize seriesSignature (fun _ _ _ _ => 1) (fun e => nomatch e)

private def seriesArena : Arena where
  signature := seriesSignature
  Law R := ∀ (m n : ℕ) {a : ℝ}, 0 < a → ∀ (p : Fin (n + 1) → ℝ),
    let b := inversePoleScale m a
    let v := largestGapSquare p
    let T := R.readout () ⟨m, n, a⟩ p
    (Summable T ↔ b * v < 1) ∧
      (b * v < 1 → HasSum T (depthWeightedMass m (n + 1) a p) ∧
        ∃ c ρ : ℝ, 0 ≤ c ∧ 0 ≤ ρ ∧ ρ < 1 ∧ ∀ k : ℕ,
          0 ≤ higherRemainderMass m (k + 1) n a p ∧
            higherRemainderMass m (k + 1) n a p ≤ c * ρ ^ (k + 1)) ∧
      (1 ≤ b * v → ∃ c : ℝ, 0 < c ∧ ∀ k : ℕ, T (2 * k + 1) ≤ -c)

private theorem constantCoefficientsRejected : ¬ seriesArena.Law constantCoefficientReadout := by
  intro h
  have hzero : largestGapSquare (n := 0) (fun _ => 0) = 0 := by
    simp [largestGapSquare]
  have hsmall : inversePoleScale 0 1 * largestGapSquare (n := 0) (fun _ => 0) < 1 := by
    rw [hzero, mul_zero]
    norm_num
  have hsum : Summable (fun _ : ℕ => (1 : ℝ)) :=
    ((h 0 0 (a := 1) (by norm_num) (fun _ => 0)).1).2 hsmall
  have hlim := tendsto_nhds_unique hsum.tendsto_atTop_zero
    (tendsto_const_nhds (x := (1 : ℝ)))
  norm_num at hlim

def seriesFamily : Registration seriesArena (type_of% @finite_gap_series_convergence) where
  actual := coefficientReadout
  bridge := Iff.rfl
  variation := ⟨@finite_gap_series_convergence, constantCoefficientReadout, constantCoefficientsRejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity seriesArena.Law
    coefficientReadout constantCoefficientReadout constantCoefficientsRejected
  dependence := by
    intro _
    refine ⟨⟨0, 0, 1⟩, (fun _ => 0), (fun _ => 1), fun h => ?_⟩
    let zeroGap : Fin 1 → ℝ := fun _ => 0
    let unitGap : Fin 1 → ℝ := fun _ => 1
    change finiteGapSeriesTerm 0 0 1 zeroGap = finiteGapSeriesTerm 0 0 1 unitGap at h
    have hZero : inversePoleScale 0 1 * largestGapSquare zeroGap < 1 := by
      norm_num [inversePoleScale, largestGapSquare, zeroGap]
    have hUnit : ¬ inversePoleScale 0 1 * largestGapSquare unitGap < 1 := by
      norm_num [inversePoleScale, largestGapSquare, unitGap]
    have ⟨hZeroIff, _⟩ := finite_gap_series_convergence 0 0 (a := 1) (by norm_num) zeroGap
    have ⟨hUnitIff, _⟩ := finite_gap_series_convergence 0 0 (a := 1) (by norm_num) unitGap
    have hsum := hZeroIff.mpr hZero
    rw [h] at hsum
    exact hUnit (hUnitIff.mp hsum)

def seriesAudit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@finite_gap_series_convergence) (Realization seriesSignature) Unit Unit where
  unitName := `D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapSeries.seriesAudit
  realizationName := `Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapSeries.seriesFamily
  realizationSource := none
  generated := false
  arena := .source ⟨seriesArena⟩
  objectArena := .source ⟨seriesArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source seriesArena ⟨seriesFamily⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize seriesSignature coefficientReadout.readout coefficientReadout.anchor)
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapSeries
    definition := none
    coordinates := #[0, 1, 2]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "value"]
      stateBinder := 4
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.ShiftedXiPoisson.NymanFiniteGapSeries
