import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Observer.Hilbert.NymanGramTailPhase
import Mathlib.Data.Finset.Lattice.Fold
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum

/-! The omitted integral is the observation in the periodic Gram certificate. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Observer.Hilbert.NymanGramTailPhase
open LeanInformationAudit

namespace Reg.D5.S3.Observer.Hilbert.NymanGramTailPhase

abbrev signature := Reg.Support.SingleDependentReadout.signature (Σ _ : ℕ, ℕ)
  (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p l => omittedGram p.1 p.2 l) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ p l =>
    (phaseEstimate p.1 p.2 l).1 + (phaseEstimate p.1 p.2 l).2 + 1) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (M k l : ℕ), 0 < M → 0 < k → 0 < l →
    |R.readout () ⟨M, k⟩ l - (phaseEstimate M k l).1| ≤ (phaseEstimate M k l).2

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  have h₁ := h 1 2 2 (by decide) (by decide) (by decide)
  change |(phaseEstimate 1 2 2).1 + (phaseEstimate 1 2 2).2 + 1 -
    (phaseEstimate 1 2 2).1| ≤ (phaseEstimate 1 2 2).2 at h₁
  linarith [(le_abs_self _).trans h₁]

private theorem observed_difference : ObservationalDependence signature actual := by
  intro _
  refine ⟨⟨1, 2⟩, 1, 2, ?_⟩
  change omittedGram 1 2 1 ≠ omittedGram 1 2 2
  have h₁ := actual_gram_tail_bound 1 2 1 (by decide) (by decide) (by decide)
  have h₂ := actual_gram_tail_bound 1 2 2 (by decide) (by decide) (by decide)
  have hperiod : Finset.range 3 = ({0, 1, 2} : Finset ℕ) := by decide
  have he₁ : phaseEstimate 1 2 1 = (0, 0) := by
    norm_num [phaseEstimate, partialSum, residueFraction, periodMax,
      show Nat.lcm 2 1 = 2 by decide, hperiod, Finset.sum_range_succ, Finset.sup'_insert, max_def]
  have he₂ : phaseEstimate 1 2 2 = (5 / 32, 1 / 48) := by
    norm_num [phaseEstimate, partialSum, residueFraction, periodMax,
      show Nat.lcm 2 2 = 2 by decide, hperiod, Finset.sum_range_succ, Finset.sup'_insert, max_def]
  rw [he₁] at h₁
  rw [he₂] at h₂
  have h₁' := abs_le.mp h₁
  have h₂' := abs_le.mp h₂
  dsimp at h₁' h₂'
  intro he
  linarith [h₁'.2, h₂'.1]

def family : Registration arena (type_of% @actual_gram_tail_bound) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨actual_gram_tail_bound, rejected, rejected_law⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := observed_difference

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@actual_gram_tail_bound) (Realization signature) Unit Unit where
  unitName := `D5.S3.Observer.Hilbert.NymanGramTailPhase.actual_gram_tail_bound.audit
  realizationName := `Reg.D5.S3.Observer.Hilbert.NymanGramTailPhase.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p l => omittedGram p.1 p.2 l) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Observer.Hilbert.NymanGramTailPhase
    definition := none
    coordinates := #[0, 1]
    readouts := #[{
      path := #["body", "body", "body", "body", "body", "body", "fn", "arg", "arg", "fn", "arg"]
      stateBinder := 2
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Observer.Hilbert.NymanGramTailPhase
