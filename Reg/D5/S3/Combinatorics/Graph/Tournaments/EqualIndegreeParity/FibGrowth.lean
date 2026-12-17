import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Combinatorics.Graph.Tournaments.EqualIndegreeParity.FibGrowth
import Reg.Support.DependentFamily
import Reg.Support.SingleDependentReadout

namespace Reg.D5.S3.Combinatorics.Graph.Tournaments.EqualIndegreeParity.FibGrowth

open _root_.EqualIndegreeParity
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open scoped goldenRatio

noncomputable section

namespace eventually_mul_pow_lt_fib_sub_one

abbrev signature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ N => Nat.fib (N - 1)) (fun e => nomatch e)

private def rejected : Realization signature :=
  realize signature (fun _ _ _ => 0) (fun e => nomatch e)

def arena : Arena where
  signature := signature
  Law R := ∀ {b : ℝ} (_hb : 0 < b) (_hba : b < φ) (C : ℝ),
    ∃ M : ℕ, 3 ≤ M ∧ ∀ N : ℕ, M ≤ N → C * b ^ N < (R.readout () () N : ℝ)

private theorem rejected_fails : ¬ arena.Law rejected := by
  intro h
  obtain ⟨M, _, hM⟩ := h (b := 1) zero_lt_one Real.one_lt_goldenRatio 0
  have impossible := hM M le_rfl
  change (0 : ℝ) * 1 ^ M < ((0 : ℕ) : ℝ) at impossible
  simp at impossible

def registration : Registration arena (type_of% (@_root_.EqualIndegreeParity.FibGrowth.eventually_mul_pow_lt_fib_sub_one)) := by
  refine {
    actual := actual
    bridge := Iff.rfl
    variation := ⟨@_root_.EqualIndegreeParity.FibGrowth.eventually_mul_pow_lt_fib_sub_one, rejected, rejected_fails⟩
    sensitivity := Reg.Support.SingleDependentReadout.sensitivity _ _ _ rejected_fails
    dependence := ?_ }
  intro i
  cases i
  refine ⟨(), (3 : ℕ), (5 : ℕ), ?_⟩
  change Nat.fib (3 - 1) ≠ Nat.fib (5 - 1)
  decide

def registration_1 :
    LeanInformationAudit.Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
      (@_root_.EqualIndegreeParity.FibGrowth.eventually_mul_pow_lt_fib_sub_one)
      (type_of% (realize signature (fun _ _ N => Nat.fib (N - 1)) (fun e => nomatch e))) Unit Unit := {
  unitName := Lean.Name.str `EqualIndegreeParity.FibGrowth.eventually_mul_pow_lt_fib_sub_one "__information_unit"
  realizationName := `Reg.D5.S3.Combinatorics.Graph.Tournaments.EqualIndegreeParity.FibGrowth.eventually_mul_pow_lt_fib_sub_one.registration
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨registration⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ N => Nat.fib (N - 1)) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Combinatorics.Graph.Tournaments.EqualIndegreeParity.FibGrowth
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "arg", "body", "arg", "body", "body", "arg", "arg"]
      stateBinder := 5
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[{ name := `relaxedAutoImplicit, value := .bool false }] }

end eventually_mul_pow_lt_fib_sub_one

end
end Reg.D5.S3.Combinatorics.Graph.Tournaments.EqualIndegreeParity.FibGrowth
