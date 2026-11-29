import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Observer.Hilbert.NymanAnchorTailPhase
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity

/-! The actual anchor integral supplies the readout in the periodic enclosure. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Observer.Hilbert.NymanGramTailPhase
open _root_.D5.S3.Observer.Hilbert.NymanAnchorTailPhase
open LeanInformationAudit

namespace Reg.D5.S3.Observer.Hilbert.NymanAnchorTailPhase

abbrev signature := Reg.Support.SingleDependentReadout.signature ℕ
  (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ M k => omittedAnchor M k) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ M k =>
    (anchorPhaseEstimate M k).1 + (anchorPhaseEstimate M k).2 + 1) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (M k : ℕ), 0 < M → 0 < k →
    |R.readout () M k - (anchorPhaseEstimate M k).1| ≤ (anchorPhaseEstimate M k).2

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h₁ := h 1 2 (by decide) (by decide)
  change |(anchorPhaseEstimate 1 2).1 + (anchorPhaseEstimate 1 2).2 + 1 -
    (anchorPhaseEstimate 1 2).1| ≤ (anchorPhaseEstimate 1 2).2 at h₁
  linarith [(le_abs_self _).trans h₁]

private theorem observed_difference : ObservationalDependence signature actual := by
  intro _
  refine ⟨1, 1, 2, ?_⟩
  change omittedAnchor 1 1 ≠ omittedAnchor 1 2
  have hz : omittedAnchor 1 1 = 0 := by
    simp [omittedAnchor, centeredFractional]
  have hw : 0 ≤ anchorWeight 2 := by
    unfold anchorWeight anchorKernel
    refine intervalIntegral.integral_nonneg (by norm_num) ?_
    intro t ht
    have ht₀ : 0 ≤ t := ht.1
    positivity
  have h₂ := actual_anchor_tail_bound 1 2 (by decide) (by decide)
  have hperiod : Finset.range 3 = ({0, 1, 2} : Finset ℕ) := by decide
  have he₂ : anchorPhaseEstimate 1 2 =
      ((1 - Real.eulerMascheroniConstant) / 4 + anchorWeight 1 / 8,
        (anchorWeight 1 - anchorWeight 2) / 8) := by
    norm_num [anchorPhaseEstimate, partialSum, residueFraction, periodMax, harmonic_succ,
      hperiod, Finset.sum_range_succ, Finset.sup'_insert, max_def]
    constructor <;> ring
  rw [he₂] at h₂
  have hlow := (abs_le.mp h₂).1
  dsimp at hlow
  have hp := Real.eulerMascheroniConstant_lt_two_thirds
  intro he
  linarith

def family : Registration arena (type_of% @actual_anchor_tail_bound) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨actual_anchor_tail_bound, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := observed_difference

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@actual_anchor_tail_bound) (Realization signature) Unit Unit where
  unitName := `D5.S3.Observer.Hilbert.NymanAnchorTailPhase.actual_anchor_tail_bound.audit
  realizationName := `Reg.D5.S3.Observer.Hilbert.NymanAnchorTailPhase.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ M k => omittedAnchor M k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Hilbert.NymanAnchorTailPhase
    definition := none
    coordinates := #[0]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 1
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Hilbert.NymanAnchorTailPhase
