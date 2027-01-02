import D5.S3.Quantum.Contextuality.ChainedDirectionMinimum
import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout

/-! Source-bound audit for the minimal chained sum over a finite direction set. -/

namespace Reg.D5.S3.Quantum.Contextuality.ChainedDirectionMinimum

open Real
open _root_.D5.S3.Quantum.Contextuality.ChainedDirectionMinimum
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit

set_option autoImplicit false

noncomputable section

abbrev chainSignature :=
  Reg.Support.SingleDependentReadout.signature ℕ (fun _ => ℕ → AddCircle π) (fun _ => ℝ)

def chainActual : Realization chainSignature :=
  realize chainSignature (fun _ n x => chainedSum n x) (fun e => nomatch e)

private def chainConstant : Realization chainSignature :=
  realize chainSignature (fun _ _ _ => -1) (fun e => nomatch e)

private theorem sinSq_coe (t : ℝ) : sinSq (t : AddCircle π) = sin t ^ 2 :=
  Function.Periodic.lift_coe _ t

private theorem chainDepends : ObservationalDependence chainSignature chainActual := by
  intro _
  refine ⟨1, fun _ => 0, fun i => if i = 1 then ((π / 2 : ℝ) : AddCircle π) else 0, ?_⟩
  change chainedSum 1 (fun _ => 0) ≠
    chainedSum 1 (fun i => if i = 1 then ((π / 2 : ℝ) : AddCircle π) else 0)
  have h0 : sinSq 0 = 0 := by simpa using sinSq_coe 0
  have h1 : sinSq ((π / 2 : ℝ) : AddCircle π) = 1 := by
    rw [sinSq_coe, sin_pi_div_two, one_pow]
  have h2 : sinSq (-((π / 2 : ℝ) : AddCircle π)) = 1 := by
    rw [← AddCircle.coe_neg, sinSq_coe]; simp
  norm_num [chainedSum, Finset.sum_range_succ, h0, h1, h2]

abbrev chainArena : Arena where
  signature := chainSignature
  Law R := ∀ (D : Finset (AddCircle π)) (_ : D.Nonempty)
    (_ : ∀ x ∈ D, x + ((π / 2 : ℝ) : AddCircle π) ∈ D),
    (∀ k ≤ (quarterPoints D).card, IsLeast (gapSums D k) (leastGapSum D k)) ∧
    (∀ n, 0 < n → IsLeast {c | ∃ x, IsChain D n x ∧ chainedSum n x = c}
      (leastGapSum D (min (2 * n) (quarterPoints D).card))) ∧
    StrictAntiOn (leastGapSum D) (Set.Icc 2 (quarterPoints D).card) ∧
    ∀ n, 0 < n →
      (∀ x, IsChain D n x → leastGapSum D (quarterPoints D).card ≤ R.readout () n x) ∧
      ((∃ x, IsChain D n x ∧ chainedSum n x = leastGapSum D (quarterPoints D).card) ↔
        (quarterPoints D).card ≤ 2 * n)

private theorem chainConstantFails : ¬ chainArena.Law chainConstant := by
  intro law
  have turn : ((π / 2 : ℝ) : AddCircle π) + ((π / 2 : ℝ) : AddCircle π) = 0 := by
    rw [← AddCircle.coe_add, add_halves, AddCircle.coe_period]
  obtain ⟨least, chain, -, bound⟩ :=
    law {0, ((π / 2 : ℝ) : AddCircle π)} (by simp) (by simp [turn])
  obtain ⟨x, hx, -⟩ := (chain 1 one_pos).1
  have low := (bound 1 one_pos).1 x hx
  obtain ⟨T, -, e⟩ := (least _ le_rfl).1
  rw [← e] at low
  have nonneg : 0 ≤ gapSum T := Finset.sum_nonneg fun _ _ => sq_nonneg _
  change gapSum T ≤ -1 at low
  linarith

def chainEvidence : Registration chainArena (type_of% @minimal_chained_sum) where
  actual := chainActual
  bridge := Iff.rfl
  variation := ⟨@minimal_chained_sum, chainConstant, chainConstantFails⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity chainArena.Law
    chainActual chainConstant chainConstantFails
  dependence := chainDepends

def chainAudit : Contract.Registration.{_,_,_,0,0,0,_,_,_,_,_,0}
    @minimal_chained_sum (Realization chainSignature) Unit Unit where
  unitName := `Reg.D5.S3.Quantum.Contextuality.ChainedDirectionMinimum.chainUnit
  realizationName := `Reg.D5.S3.Quantum.Contextuality.ChainedDirectionMinimum.chainEvidence
  realizationSource := none
  generated := false
  arena := .source ⟨chainArena⟩
  objectArena := .source ⟨chainArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source chainArena ⟨chainEvidence⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize chainSignature (fun _ n x => chainedSum n x)
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Quantum.Contextuality.ChainedDirectionMinimum
    definition := none
    coordinates := #[3]
    readouts := #[{
      path := #["body", "body", "body", "arg", "arg", "arg", "body", "body", "fn", "arg",
        "body", "body", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Quantum.Contextuality.ChainedDirectionMinimum
