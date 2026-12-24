import D5.S3.Analytic.Fourier.CauchyCornerCenteredRank
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source equivalence for the amplitude in the centered Cauchy tail bound. -/

set_option autoImplicit false

noncomputable section

open LeanInformationAudit
open _root_.D5.S3.Analytic.Fourier.CauchyCornerTail (tailKernel)
open _root_.D5.S3.Analytic.Fourier.CauchyCornerCenteredRank (cauchy_corner_centered_rank_approximation)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open MeasureTheory MeasureTheory.Measure NullConeGravity HilbertSchmidt Set

namespace Reg.D5.S3.Analytic.Fourier.CauchyCornerCenteredRank

local notation "vol" => (volume : Measure ℝ)
local notation "Line" => (Lp ℂ 2 vol)

private abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℝ) (fun _ => ℝ)

private def actual : Realization signature :=
  realize signature (fun _ _ x => Real.sqrt x) (fun e => nomatch e)

private def negative : Realization signature :=
  realize signature (fun _ _ _ => (-1 : ℝ)) (fun e => nomatch e)

private def law (R : Realization signature) : Prop :=
  ∀ (a m N : ℝ), 0 < a → 0 < m → 0 < N → ∀ k : ℕ,
    let S := N + m / 2
    let q := m / (2 * Real.sqrt (a ^ 2 + S ^ 2))
    let θ := Real.arctan (a / S)
    q < 1 ∧
      ∃ (hK : MemLp (tailKernel a m (Ioi N)) 2 (Measure.prod vol vol))
        (hT : IsTraceClass (integralKernelOp vol (tailKernel a m (Ioi N)) hK))
        (Q : TraceClass Line),
        Q.1.toLinearMap.rank ≤ (k : Cardinal) ∧
          ‖TraceClass.ofOperator _ hT - Q‖ ≤
            R.readout () () (m / a * θ) * q ^ k /
              (Real.sqrt (2 * (k : ℝ) + 1) * (1 - q))

private def arena : Arena where
  signature := signature
  Law := law

private theorem negative_fails : ¬ arena.Law negative := by
  intro h
  obtain ⟨hq, hK, hT, Q, _, herror⟩ := h 1 1 1 zero_lt_one zero_lt_one zero_lt_one 0
  let q : ℝ := 1 / (2 * Real.sqrt (1 ^ 2 + (1 + 1 / 2) ^ 2))
  change q < 1 at hq
  change ‖TraceClass.ofOperator _ hT - Q‖ ≤
    (-1) * q ^ 0 / (Real.sqrt (2 * ((0 : ℕ) : ℝ) + 1) * (1 - q)) at herror
  have hneg : (-1 : ℝ) / (1 - q) < 0 :=
    div_neg_of_neg_of_pos (by norm_num) (sub_pos.mpr hq)
  have hle : ‖TraceClass.ofOperator _ hT - Q‖ ≤ (-1 : ℝ) / (1 - q) := by
    simpa only [pow_zero, mul_one, Nat.cast_zero, mul_zero, zero_add, Real.sqrt_one, one_mul]
      using herror
  exact (not_lt_of_ge ((norm_nonneg _).trans hle)) hneg

def family : Registration arena (type_of% cauchy_corner_centered_rank_approximation) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨cauchy_corner_centered_rank_approximation, negative, negative_fails⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual negative negative_fails
  dependence := by
    change ObservationalDependence signature actual
    intro _
    refine ⟨(), (0 : ℝ), (1 : ℝ), ?_⟩
    norm_num [actual, realize]

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    cauchy_corner_centered_rank_approximation (Realization signature) Unit Unit where
  unitName :=
    `D5.S3.Analytic.Fourier.CauchyCornerCenteredRank.cauchy_corner_centered_rank_approximation.audit
  realizationName := `Reg.D5.S3.Analytic.Fourier.CauchyCornerCenteredRank.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ x => Real.sqrt x) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Analytic.Fourier.CauchyCornerCenteredRank
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "body", "body", "body", "body",
        "arg", "arg", "body", "arg", "body", "arg", "body", "arg", "arg", "fn",
        "arg", "fn", "arg", "fn"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Analytic.Fourier.CauchyCornerCenteredRank
