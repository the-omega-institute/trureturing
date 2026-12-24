/- GID: D5/S3/Combinatorics/Permutation/WirdaneCyclotomicRefutation
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Permutation/WirdaneCyclotomicRefutation
   mirror-E: none(waiver:kernel-checked-refutation)
   anchors: [mathlib/module/Mathlib.Data.Fintype.Perm,mathlib/module/Mathlib.RingTheory.RootsOfUnity.Complex]
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Permutation/WirdaneCyclotomicRefutation.claim; result=D5/S3/Combinatorics/Permutation/WirdaneCyclotomicRefutation.result; claim=D5/S3/Combinatorics/Permutation/WirdaneCyclotomicRefutation.claim
   digest: The diagonal at row two and order three refutes Wirdane's cyclotomic Catalan conjecture. -/

/-
proof_shape: result: content
escape_witness: diagonalTwo; specializedWeight_eq_pow
admission_basis: open-problem-resolution (#45139; Refuted)
proof_shape: specializedWeight_eq_pow: content; consumer: diagonalTwo
proof_shape: swapTwo_ne_identityTwo: content; consumer: avoidingTwo, diagonalTwo
proof_shape: avoidingTwo: content; consumer: diagonalTwo
proof_shape: identityTwo_inversions: content; consumer: diagonalTwo
proof_shape: swapTwo_inversions: content; consumer: diagonalTwo
proof_shape: diagonalTwo: content; consumer: result
-/

import Mathlib.Data.Fintype.Perm
import Mathlib.RingTheory.RootsOfUnity.Complex
import Mathlib.Tactic.NormNum

/-!
# Wirdane Youssouf's cyclotomic Catalan conjecture

arXiv:2605.14682v1, Definition 3.1, Corollary 6.5 and Conjecture 6.6.
-/

namespace WirdaneCyclotomic

open scoped BigOperators

/-- In a 312 occurrence, the first value is largest and the second is smallest. -/
def avoids312 {n : ℕ} (π : Equiv.Perm (Fin n)) : Prop :=
  ∀ i j k : Fin n, i < j → j < k → ¬ (π j < π k ∧ π k < π i)

instance {n : ℕ} (π : Equiv.Perm (Fin n)) : Decidable (avoids312 π) := by
  unfold avoids312
  infer_instance

private def inversionPairs {n : ℕ} (π : Equiv.Perm (Fin n)) : Finset (Fin n × Fin n) :=
  Finset.univ.filter fun ij => ij.1 < ij.2 ∧ π ij.2 < π ij.1

/-- The cardinality of the set of increasing index pairs with decreasing values. -/
def inversionCount {n : ℕ} (π : Equiv.Perm (Fin n)) : ℕ :=
  (inversionPairs π).card

/-- Residues `0, …, μ - 1` index the factors, with `0` representing the paper's
index `μ`. The value `π ij.1` is converted to a one-based label. -/
private def residue {n : ℕ} (π : Equiv.Perm (Fin n)) (μ : ℕ) (ij : Fin n × Fin n) : ℕ :=
  ((π ij.1).val + 1) % μ

private noncomputable def specializedWeight {n : ℕ} (π : Equiv.Perm (Fin n))
    (μ : ℕ) (ω : ℂ) : ℂ :=
  ∏ r ∈ Finset.range μ, ω ^ ((inversionPairs π).filter fun ij => residue π μ ij = r).card

private theorem specializedWeight_eq_pow {n μ : ℕ} (hμ : 0 < μ) (π : Equiv.Perm (Fin n))
    (ω : ℂ) : specializedWeight π μ ω = ω ^ inversionCount π := by
  rw [specializedWeight, Finset.prod_pow_eq_pow_sum, inversionCount]
  congr 1
  exact (Finset.card_eq_sum_card_fiberwise
    (s := inversionPairs π) (t := Finset.range μ) (f := residue π μ)
    (fun ij _ => Finset.mem_range.mpr (Nat.mod_lt _ hμ))).symm

/-- At column `k = n`, the cumulative union in Definition 3.1 admits every
312-avoiding permutation of arity `n`. Each residue variable in Definition 6.2
is set to `ω`. -/
noncomputable def diagonal (n μ : ℕ) (ω : ℂ) : ℂ :=
  ∑ π ∈ Finset.univ.filter (avoids312 (n := n)), specializedWeight π μ ω

/-- Section 6 uses this particular primitive root. -/
noncomputable def cyclotomicRoot (μ : ℕ) : ℂ :=
  Complex.exp (2 * (Real.pi : ℂ) * Complex.I / (μ : ℂ))

/-- Conjecture 6.6 for the diagonal and the root specified in Section 6. -/
def claim : Prop :=
  ∀ n μ : ℕ, μ ∣ n + 1 →
    diagonal n μ (cyclotomicRoot μ) = (μ : ℂ)⁻¹ * ((n + 1).choose ((n + 1) / μ) : ℂ)

private def identityTwo : Equiv.Perm (Fin 2) := Equiv.refl _
private def swapTwo : Equiv.Perm (Fin 2) := Equiv.swap 0 1

private theorem swapTwo_ne_identityTwo : swapTwo ≠ identityTwo := by
  intro h
  have hzero := congrArg (fun π : Equiv.Perm (Fin 2) => π 0) h
  simp [identityTwo, swapTwo] at hzero

private theorem avoidingTwo :
    Finset.univ.filter (avoids312 (n := 2)) = {identityTwo, swapTwo} := by
  have hcard : ({identityTwo, swapTwo} : Finset (Equiv.Perm (Fin 2))).card = 2 := by
    simp [swapTwo_ne_identityTwo.symm]
  have hall : ({identityTwo, swapTwo} : Finset (Equiv.Perm (Fin 2))) = Finset.univ := by
    apply Finset.eq_of_subset_of_card_le (Finset.subset_univ _)
    rw [hcard, Finset.card_univ, Fintype.card_perm, Fintype.card_fin]
    decide
  have havoid (π : Equiv.Perm (Fin 2)) : avoids312 π := by
    intro i j k hij hjk
    omega
  rw [Finset.filter_true_of_mem (fun π _ => havoid π), ← hall]

private theorem identityTwo_inversions : inversionCount identityTwo = 0 := by
  decide

private theorem swapTwo_inversions : inversionCount swapTwo = 1 := by
  decide

/-- The two permutations contribute weights `1` and `ω`. -/
private theorem diagonalTwo {μ : ℕ} (hμ : 0 < μ) (ω : ℂ) : diagonal 2 μ ω = 1 + ω := by
  rw [diagonal, avoidingTwo, Finset.sum_insert, Finset.sum_singleton,
    specializedWeight_eq_pow hμ, specializedWeight_eq_pow hμ,
    identityTwo_inversions, swapTwo_inversions, pow_zero, pow_one]
  simpa using swapTwo_ne_identityTwo.symm

/-- Row two at the primitive cube root refutes the universal identity. -/
theorem result : ¬ claim := by
  intro h
  have hroot : IsPrimitiveRoot (cyclotomicRoot 3) 3 :=
    Complex.isPrimitiveRoot_exp 3 (by decide)
  have hformula := h 2 3 (by decide)
  have hrhs : ((3 : ℕ) : ℂ)⁻¹ * ((2 + 1 : ℕ).choose ((2 + 1 : ℕ) / 3) : ℂ) = 1 := by
    norm_num [Nat.choose]
  rw [diagonalTwo (by decide : 0 < 3), hrhs] at hformula
  have hzero : cyclotomicRoot 3 = 0 := add_left_cancel (hformula.trans (add_zero 1).symm)
  exact hroot.ne_zero (by decide) hzero

end WirdaneCyclotomic
