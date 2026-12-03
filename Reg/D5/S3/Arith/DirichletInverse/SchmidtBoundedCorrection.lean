import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Arith.DirichletInverse.SchmidtBoundedCorrection
import Reg.Support.DependentFamily

namespace Reg.D5.S3.Arith.DirichletInverse.SchmidtBoundedCorrection

open _root_.D5.S3.Arith.DirichletInverse.SchmidtBoundedCorrection
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open LeanInformationAudit
open Finset PowerSeries
open _root_.D5.S3.Arith.DirichletInverse.SchmidtPartitionKernels

set_option autoImplicit false

abbrev signature : Signature where
  Params := Unit
  State := fun _ => ArithmeticFunction ℝ
  Role := Unit
  finiteRole := inferInstance
  nonemptyRole := inferInstance
  Output := fun _ _ => ℝ
  Anchor := Empty
  finiteAnchor := inferInstance

noncomputable def actual : Realization signature :=
  realize signature (fun _ _ input => input 1) (fun e => nomatch e)

private def zeroReadout : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law r :=
    ∃ input inverse : ArithmeticFunction ℝ,
      r.readout () () input = 2 ∧ input 2 = 10 ∧
      (∀ n > 0, input n = 2 * (1 + 4 * (if 2 ∣ n then 1 else 0))) ∧
      (∀ n > 0, 1 ≤ input n ∧ (input n = 2 ∨ input n = 10)) ∧
      (∀ n ≥ 3, input n ≤ 10 * |qStar n|) ∧
      input * inverse = 1 ∧ inverse * input = 1 ∧
      (∀ n, |inverse n| ≤ (n : ℝ)^2) ∧
      (∀ n, c1 inverse n = ∑ j ∈ Icc 1 n, inverse j * q (n-j)) ∧
      (∀ n, c2 inverse n = ∑ j ∈ Icc 1 n, inverse j * qStar (n-j)) ∧
      (∀ x, paperSign x = if x = 0 then 1 else |x|/x) ∧
      BothSigns (c1 inverse) ∧ BothSigns (fun n => (-1 : ℝ)^n * c2 inverse n) ∧
      (¬ ∃ N : ℕ, ∀ n ≥ N, paperSign (c2 inverse (n+1)) = -paperSign (c2 inverse n)) ∧
      (¬ ∃ N : ℕ, ∃ s : ℝ, ∀ n ≥ N, paperSign (c1 inverse n) = s)

private theorem zeroReadout_fails : ¬ arena.Law zeroReadout := by
  rintro ⟨input, inverse, h, _⟩
  change (0 : ℝ) = 2 at h
  norm_num at h

noncomputable def registration : Registration arena (type_of% theorem_1_4_A_and_B_fail) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨theorem_1_4_A_and_B_fail, zeroReadout, zeroReadout_fails⟩
  sensitivity := by
    constructor
    · intro i
      refine ⟨zeroReadout, ?_, rfl, zeroReadout_fails⟩
      intro j h
      exact (h (@Subsingleton.elim Unit _ j i)).elim
    · intro i
      exact nomatch i
  dependence := by
    intro i
    obtain ⟨input, _, h, _⟩ := theorem_1_4_A_and_B_fail
    refine ⟨(), input, (0 : ArithmeticFunction ℝ), ?_⟩
    change input 1 ≠ (0 : ArithmeticFunction ℝ) 1
    rw [h]
    norm_num

noncomputable def audit : Contract.Registration.{_,_,_,0,0,0,0,0,0,0,0,0}
    theorem_1_4_A_and_B_fail (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.DirichletInverse.SchmidtBoundedCorrection.theorem_1_4_A_and_B_fail.audit
  realizationName := `Reg.D5.S3.Arith.DirichletInverse.SchmidtBoundedCorrection.registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ input => input 1) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.DirichletInverse.SchmidtBoundedCorrection
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["arg", "body", "arg", "body", "fn", "arg", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }]
  }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Arith.DirichletInverse.SchmidtBoundedCorrection
