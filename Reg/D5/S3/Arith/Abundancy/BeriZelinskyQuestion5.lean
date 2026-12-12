import LeanInformationAuditInterface.Contract.Registration
import D5.S3.Arith.Abundancy.BeriZelinskyQuestion5
import D5.S3.Arith.Abundancy.BeriZelinskyQuestion6
import Reg.Support.SingleDependentReadout

/-! Observe the perturbed crossing length across all natural indices. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

noncomputable section

open LeanInformationAudit
open scoped BigOperators
open _root_.D5.S3.Arith.Abundancy.BeriZelinskyQuestion5 (ks_lt_a)
open _root_.D5.S3.Arith.Abundancy.BeriZelinskyQuestion6 (KS a ksProduct ksFactor)
open _root_.D5.S3.Arith.OmegaGreedyPermutation (prime)
open _root_.D5.S3.Arith.Robin.GoldenResidualFive (eulerFactor)
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily

namespace Reg.D5.S3.Arith.Abundancy.BeriZelinskyQuestion5

abbrev signature : Signature :=
  _root_.Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

def actual : Realization signature :=
  realize signature (fun _ _ n => KS n) (fun e => nomatch e)

def rejected : Realization signature :=
  realize signature (fun _ _ n => a n) (fun e => nomatch e)

abbrev arena : Arena where
  signature := signature
  Law R := ∀ n : ℕ, R.readout () () n < a n

private theorem rejected_law : ¬ arena.Law rejected := by
  intro h
  exact (lt_irrefl (a 1)) (h 1)

private theorem ks_one_ne_ks_two : KS 1 ≠ KS 2 := by
  have firstCrossing : (1 : ℕ) ∈ {k : ℕ | 1 ≤ k ∧ 2 < ksProduct 1 k} := by
    refine ⟨le_rfl, ?_⟩
    have firstPrime : prime 0 = 2 := Nat.nth_prime_zero_eq_two
    change (2 : ℝ) < ∏ i ∈ Finset.Ico 0 (0 + 1), ksFactor (prime i)
    rw [Nat.Ico_succ_singleton, Finset.prod_singleton, firstPrime]
    norm_num [ksFactor, eulerFactor]
  have firstNonempty : Set.Nonempty {k : ℕ | 1 ≤ k ∧ 2 < ksProduct 1 k} :=
    ⟨1, firstCrossing⟩
  have firstLength : KS 1 = 1 :=
    le_antisymm (Nat.sInf_le firstCrossing) (Nat.sInf_mem firstNonempty).1
  intro h
  have secondLength : sInf {k : ℕ | 1 ≤ k ∧ 2 < ksProduct 2 k} = 1 :=
    h.symm.trans firstLength
  have secondCrossing := Nat.sInf_mem (Nat.nonempty_of_sInf_eq_succ (k := 0) secondLength)
  rw [secondLength] at secondCrossing
  have impossible : (2 : ℝ) < ksProduct 2 1 := secondCrossing.2
  have secondPrime : prime 1 = 3 := Nat.nth_prime_one_eq_three
  change (2 : ℝ) < ∏ i ∈ Finset.Ico 1 (1 + 1), ksFactor (prime i) at impossible
  rw [Nat.Ico_succ_singleton, Finset.prod_singleton, secondPrime] at impossible
  norm_num [ksFactor, eulerFactor] at impossible

def family : Registration arena (type_of% @ks_lt_a) where
  actual := actual
  bridge := Iff.rfl
  variation := ⟨@ks_lt_a, rejected, rejected_law⟩
  sensitivity := _root_.Reg.Support.SingleDependentReadout.sensitivity
    arena.Law actual rejected rejected_law
  dependence := by
    intro role
    exact ⟨(), 1, 2, ks_one_ne_ks_two⟩

def audit : Contract.Registration.{_, _, _, 0, 0, 0, _, _, _, _, _, 0}
    (@ks_lt_a) (Realization signature) Unit Unit where
  unitName := `D5.S3.Arith.Abundancy.BeriZelinskyQuestion5.ks_lt_a.audit
  realizationName := `Reg.D5.S3.Arith.Abundancy.BeriZelinskyQuestion5.family
  realizationSource := none
  generated := false
  arena := .source ⟨arena⟩
  objectArena := .source ⟨arena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source arena ⟨family⟩
  correspondence := { stage := .evidence, objectStage := .evidence }
  bundleNonempty := .absent
  readout := some (realize signature (fun _ _ n => KS n) (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Arith.Abundancy.BeriZelinskyQuestion5
    definition := none
    coordinates := #[]
    readouts := #[{
      -- The body is `@LT.lt Nat inst (KS n) (a n)`, with `KS n` on the left.
      path := #["body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end Reg.D5.S3.Arith.Abundancy.BeriZelinskyQuestion5
