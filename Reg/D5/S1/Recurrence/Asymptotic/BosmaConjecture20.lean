import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S1.Recurrence.Asymptotic.BosmaConjecture20

/-! The ordinary finite truncation sequence in the limit clause of Conjecture 20. -/

namespace Reg.D5.S1.Recurrence.Asymptotic.BosmaConjecture20

open _root_.D5.S1.Recurrence.Asymptotic.BosmaConjecture20
open _root_.D5.S1.Recurrence.ContinuedFractionTailBeattyRefutation (IsTail)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit Filter
open scoped Topology

noncomputable section

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature (Σ _ : ℕ, ℕ)
    (fun _ => ℕ) (fun _ => ℝ)

def actual : Realization signature :=
  realize signature (fun _ p k => ordinaryTruncation p.1 p.2 k) (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ (u : ℕ) (_hu : 1 ≤ u),
    (∃! x : ℝ, ∃ s : ℕ → ℝ, s 1 = x ∧
      ∀ n : ℕ, 1 ≤ n →
        0 < s n ∧ s (n + 1) = (n : ℝ) ^ 2 / (s n - base u n)) ∧
    (∀ t : ℕ → ℝ, IsTail u (-1) t → ∀ n : ℕ, 1 ≤ n →
      ⌊t n⌋ = ⌊beattyLine u n⌋ ∧
      Tendsto (R.readout () ⟨u, n⟩) atTop (𝓝 (t n)) ∧
      ∀ᶠ k in atTop, ⌊ordinaryTruncation u n k⌋ = ⌊beattyLine u n⌋)

private theorem zeroReadout_rejected : ¬ arena.Law zeroReadout := by
  intro law
  have atOne := law 1 le_rfl
  obtain ⟨_, ⟨s, _, forward⟩, _⟩ := atOne.1
  have tail : IsTail 1 (-1) s := by
    intro n hn
    have nextPositive := (forward (n + 1) (by omega)).1
    have recurrence := (forward n hn).2
    have denominatorNonzero : s n - base 1 n ≠ 0 := by
      intro h
      rw [h, div_zero] at recurrence
      exact nextPositive.ne' recurrence
    have backward : s n - base 1 n = (n : ℝ) ^ 2 / s (n + 1) :=
      (eq_div_iff nextPositive.ne').2
        ((mul_comm _ _).trans ((eq_div_iff denominatorNonzero).1 recurrence))
    refine ⟨(forward n hn).1, ?_⟩
    unfold base at backward
    linarith only [backward]
  have zeroLimit := (atOne.2 s tail 1 le_rfl).2.1
  change Tendsto (fun _ : ℕ => (0 : ℝ)) atTop (𝓝 (s 1)) at zeroLimit
  exact (forward 1 le_rfl).1.ne' (tendsto_nhds_unique zeroLimit tendsto_const_nhds)

private theorem depth_dependence : ObservationalDependence signature actual := by
  intro role
  refine ⟨⟨1, 1⟩, 0, 1, ?_⟩
  change ordinaryTruncation 1 1 0 ≠ ordinaryTruncation 1 1 1
  have depthZero : ordinaryTruncation 1 1 0 = base 1 1 := rfl
  have depthOne : ordinaryTruncation 1 1 1 =
      base 1 1 + (↑(1 : ℕ) : ℝ) ^ 2 / base 1 (1 + 1) := rfl
  rw [depthZero, depthOne]
  norm_num [base]

def sourceRegistration : Registration arena (type_of% @conjecture20) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@conjecture20, zeroReadout, zeroReadout_rejected⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual zeroReadout zeroReadout_rejected
  dependence := depth_dependence

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@conjecture20) (Realization signature) Unit Unit where
  unitName := `D5.S1.Recurrence.Asymptotic.BosmaConjecture20.conjecture20.__information_unit
  realizationName := `Reg.D5.S1.Recurrence.Asymptotic.BosmaConjecture20.sourceRegistration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨sourceRegistration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ p k => ordinaryTruncation p.1 p.2 k) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S1.Recurrence.Asymptotic.BosmaConjecture20
    definition := none
    coordinates := #[0, 4]
    readouts := #[{
      -- The first argument of Tendsto in the second clause of the theorem.
      path := #["body", "body", "arg", "body", "body", "body", "body",
        "arg", "fn", "arg", "fn", "fn", "arg"]
      stateBinder := 0
      functionOperand := true
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end
end Reg.D5.S1.Recurrence.Asymptotic.BosmaConjecture20
