import LeanInformationAuditInterface.Contract.Registration
import Reg.Support.SingleDependentReadout
import D5.S3.Algebra.FiniteRings.Telveenus.Counts
import Mathlib.Tactic.NormNum

/-! Four-slot registrations for the Telveenus cubic count theorems. -/

set_option autoImplicit false

namespace Reg.D5.S3.Algebra.FiniteRings.Telveenus.Counts

open scoped BigOperators
open LeanInformationAudit
open _root_.D5.S3.ConceptDynamics.InformationEscape.DependentFamily
open _root_.D5.S3.Algebra.FiniteRings.Telveenus
  (cubic_permutation_card cubic_complete_card permutationContribution completeContribution)
open _root_.D5.S3.Algebra.FiniteRings.Telveenus.Quadratic (S)
open _root_.D5.S3.Algebra.FiniteRings.Telveenus.Kernels (residueCard)
open _root_.D5.S3.Algebra.FiniteRings.Telveenus.PrimePowerCounts (residueWeight)

noncomputable section

private abbrev countSignature : Signature :=
  Reg.Support.SingleDependentReadout.signature Unit (fun _ => ℕ) (fun _ => ℕ)

private def rejected : Realization countSignature :=
  realize countSignature (fun _ _ _ => 0) (fun e => nomatch e)

private theorem primeProduct {p : ℕ} (hp : p.Prime) (f : ℕ → ℕ) :
    (∏ q : p.primeFactors, f q) = f p := by
  rw [Finset.prod_coe_sort (s := p.primeFactors) (f := f), hp.primeFactors, Finset.prod_singleton]

private theorem kernelFive :
    (5 : ℕ) ^ 2 / (∏ p : (5 : ℕ).primeFactors, residueCard p) = 1 := by
  rw [primeProduct Nat.prime_five residueCard]
  norm_num [residueCard]

private def permutationActual : Realization countSignature :=
  realize countSignature (fun _ _ n =>
    Nat.card {f : Polynomial (S n) // f.natDegree = 3 ∧ Function.Bijective f.eval})
    (fun e => nomatch e)

def permutationArena : Arena where
  signature := countSignature
  Law r := ∀ {n : ℕ} (_hn : 2 < n),
    let K := n ^ 2 / (∏ p : n.primeFactors, residueCard p)
    let η : ℕ := if 3 ∣ n then 2 else 1
    r.readout () () n =
      K ^ 3 * (η * K - 1) * (∏ p : n.primeFactors, permutationContribution p)

private theorem permutationThree : permutationActual.readout () () 3 = 810 := by
  refine Eq.trans (cubic_permutation_card (n := 3) (by decide)) ?_
  rw [primeProduct Nat.prime_three residueCard,
    primeProduct Nat.prime_three permutationContribution]
  norm_num [residueCard, permutationContribution, residueWeight]

private theorem permutationFive : permutationActual.readout () () 5 = 0 := by
  refine Eq.trans (cubic_permutation_card (n := 5) (by decide)) ?_
  simp only [kernelFive, ite_eq_right (by decide : ¬ (3 : ℕ) ∣ 5), one_mul, Nat.sub_self,
    mul_zero, zero_mul]

private theorem permutationRejects : ¬ permutationArena.Law rejected := by
  intro h
  have hz : (0 : ℕ) = permutationActual.readout () () 3 :=
    Eq.trans (h (n := 3) (by decide)) (Eq.symm (cubic_permutation_card (n := 3) (by decide)))
  rw [permutationThree] at hz
  exact (by decide : (0 : ℕ) ≠ 810) hz

def permutationFamily : Registration permutationArena (type_of% (@cubic_permutation_card)) where
  actual := permutationActual
  bridge := Iff.rfl
  variation := ⟨@cubic_permutation_card, rejected, permutationRejects⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    permutationArena.Law permutationActual rejected permutationRejects
  dependence := by
    intro role
    cases role
    refine ⟨(), (3 : ℕ), (5 : ℕ), ?_⟩
    change permutationActual.readout () () 3 ≠ permutationActual.readout () () 5
    rw [permutationThree, permutationFive]
    decide

def permutationBinding :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@cubic_permutation_card) (Realization countSignature) Unit Unit where
  unitName := `D5.S3.Algebra.FiniteRings.Telveenus.cubic_permutation_card.__information_unit
  realizationName := ``permutationFamily
  realizationSource := none
  generated := false
  arena := .source ⟨permutationArena⟩
  objectArena := .source ⟨permutationArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source permutationArena ⟨permutationFamily⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize countSignature (fun _ _ n =>
    Nat.card {f : Polynomial (S n) // f.natDegree = 3 ∧ Function.Bijective f.eval})
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.FiniteRings.Telveenus.Counts
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

private def completeActual : Realization countSignature :=
  realize countSignature (fun _ _ n =>
    Nat.card {f : Polynomial (S n) // f.natDegree = 3 ∧ Function.Bijective f.eval ∧
      Function.Bijective (f + Polynomial.X).eval})
    (fun e => nomatch e)

def completeArena : Arena where
  signature := countSignature
  Law r := ∀ {n : ℕ} (_hn : 2 < n),
    let K := n ^ 2 / (∏ p : n.primeFactors, residueCard p)
    r.readout () () n =
      K ^ 3 * (K - 1) * (∏ p : n.primeFactors, completeContribution p)

private theorem completeThree : completeActual.readout () () 3 = 162 := by
  refine Eq.trans (cubic_complete_card (n := 3) (by decide)) ?_
  rw [primeProduct Nat.prime_three residueCard, primeProduct Nat.prime_three completeContribution]
  norm_num [residueCard, completeContribution, residueWeight]

private theorem completeFive : completeActual.readout () () 5 = 0 := by
  refine Eq.trans (cubic_complete_card (n := 5) (by decide)) ?_
  simp only [kernelFive, Nat.sub_self, mul_zero, zero_mul]

private theorem completeRejects : ¬ completeArena.Law rejected := by
  intro h
  have hz : (0 : ℕ) = completeActual.readout () () 3 :=
    Eq.trans (h (n := 3) (by decide)) (Eq.symm (cubic_complete_card (n := 3) (by decide)))
  rw [completeThree] at hz
  exact (by decide : (0 : ℕ) ≠ 162) hz

def completeFamily : Registration completeArena (type_of% (@cubic_complete_card)) where
  actual := completeActual
  bridge := Iff.rfl
  variation := ⟨@cubic_complete_card, rejected, completeRejects⟩
  sensitivity := Reg.Support.SingleDependentReadout.sensitivity
    completeArena.Law completeActual rejected completeRejects
  dependence := by
    intro role
    cases role
    refine ⟨(), (3 : ℕ), (5 : ℕ), ?_⟩
    change completeActual.readout () () 3 ≠ completeActual.readout () () 5
    rw [completeThree, completeFive]
    decide

def completeBinding :
    Contract.Registration.{_, _, _, 0, 0, 0, _, _, 0, 0, 0, 0}
      (@cubic_complete_card) (Realization countSignature) Unit Unit where
  unitName := `D5.S3.Algebra.FiniteRings.Telveenus.cubic_complete_card.__information_unit
  realizationName := ``completeFamily
  realizationSource := none
  generated := false
  arena := .source ⟨completeArena⟩
  objectArena := .source ⟨completeArena⟩
  catalog := Lean.Name.anonymous
  localNames := false
  realization := .source completeArena ⟨completeFamily⟩
  correspondence := {stage := .evidence, objectStage := .evidence}
  bundleNonempty := .absent
  readout := some (realize countSignature (fun _ _ n =>
    Nat.card {f : Polynomial (S n) // f.natDegree = 3 ∧ Function.Bijective f.eval ∧
      Function.Bijective (f + Polynomial.X).eval})
    (fun e => nomatch e))
  variation := .absent
  sensitivity := .absent
  partialSensitivity := none
  escapeFrom := none
  sourceSelection := some {
    owner := `D5.S3.Algebra.FiniteRings.Telveenus.Counts
    definition := none
    coordinates := #[]
    readouts := #[{
      path := #["body", "body", "body", "fn", "arg"]
      stateBinder := 0
      functionOperand := false
      stateOperand := none
      booleanPredicate := false }] }
  continuation := .unknown
  familyRecord := none
  options := #[]

end

end Reg.D5.S3.Algebra.FiniteRings.Telveenus.Counts
