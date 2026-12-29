/- GID: D5/S3/Arith/CyclotomicFields/GoldenNormChain
   generality: G
   mirror-B: D5/B/S3/Arith/CyclotomicFields/GoldenNormChain
   mirror-E: none(waiver:finite-logarithmic-coefficient-chain-arithmetic)
   anchors: []
   utility: none
   digest: Finite prime-field logarithmic-coefficient chains, complete linear obstruction, and signed golden refinement. -/

import D5.S3.Arith.CyclotomicFields.GoldenAnalyticMoment
import Mathlib.FieldTheory.Finite.Basic

open Finset
namespace D5.S3.Arith.CyclotomicFields.GoldenNormChain

variable {p : ℕ} [Fact p.Prime]

/-- Newton logarithmic coefficient represented by inverse root powers.
Repeated roots are represented by repeated indices. -/
def logarithmicCoeff {ι : Type*} [Fintype ι] (x : ι → ZMod p) (n : ℕ) : ZMod p :=
  -(∑ i, x i ^ n)

theorem logarithmicCoeff_mul_prime {ι : Type*} [Fintype ι]
    (x : ι → ZMod p) (n : ℕ) :
    logarithmicCoeff x (n * p) = logarithmicCoeff x n := by
  unfold logarithmicCoeff
  congr 1
  apply Finset.sum_congr rfl
  intro i _
  rw [pow_mul, ZMod.pow_card]

theorem logarithmicCoeff_prime_chain {ι : Type*} [Fintype ι]
    (x : ι → ZMod p) (n k : ℕ) :
    logarithmicCoeff x (n * p^k) = logarithmicCoeff x n := by
  induction k with
  | zero => simp
  | succ k ih =>
      rw [pow_succ, ← Nat.mul_assoc, logarithmicCoeff_mul_prime, ih]

/-- Coefficients already arranged into prime-power chains, with finite
zero-padding permitted. -/
def chainSum {J K : Type*} [Fintype K] (B : J → K → ZMod p) (j : J) : ZMod p :=
  ∑ k, B j k

theorem chainPairing {J K : Type*} [Fintype J] [Fintype K]
    (B : J → K → ZMod p) (b : J → ZMod p) :
    (∑ j, ∑ k, B j k * b j) = ∑ j, chainSum B j * b j := by
  apply Finset.sum_congr rfl
  intro j _
  rw [chainSum, Finset.sum_mul]

theorem primeChainPairing {ι J : Type*} [Fintype ι] [Fintype J]
    (x : ι → ZMod p) (n : J → ℕ) (K : ℕ) (B : J → Fin K → ZMod p) :
    (∑ j, ∑ k, B j k * logarithmicCoeff x (n j * p^k.val)) =
      ∑ j, chainSum B j * logarithmicCoeff x (n j) := by
  simp only [logarithmicCoeff_prime_chain]
  exact chainPairing B _

/-- The linear obstruction vanishes identically iff every chain sum
vanishes. This assumes independent formal test coordinates, not that
arbitrary coordinates have yet been realized by a polynomial unit. -/
theorem chainPairing_zero_iff {J K : Type*} [Fintype J] [Fintype K]
    (B : J → K → ZMod p) :
    (∀ b : J → ZMod p, (∑ j, ∑ k, B j k * b j) = 0) ↔
      ∀ j, chainSum B j = 0 := by
  classical
  constructor
  · intro h j
    specialize h (fun i => if i = j then 1 else 0)
    rw [chainPairing] at h
    simpa using h
  · intro h b
    rw [chainPairing]
    simp [h]

/-- Exact signed conductor-five weight refinement from the protected
GoldenAnalyticMoment supplier, now in the prime-field coefficient chain. -/
theorem signedChainRefinement (r : ℕ) (m b : ZMod 5)
    (hr : (r : ZMod 5) ≠ 0) (hm : m ≠ 0) :
    (∑ t ∈ Finset.range r,
      (GoldenAnalyticMoment.weight ((r : ZMod 5)*m) (b+m*(t : ZMod 5)) : ZMod p))
      = (GoldenAnalyticMoment.weight m b : ZMod p) := by
  rw [← Int.cast_sum, GoldenAnalyticMoment.weight_full_distribution r m b hr hm]

theorem signedChainRefinementPairing {J : Type*} [Fintype J]
    (r : ℕ) (m : J → ZMod 5) (b : J → ZMod 5)
    (v : J → ZMod p) (hr : (r : ZMod 5) ≠ 0) (hm : ∀ j, m j ≠ 0) :
    (∑ j, ∑ t ∈ Finset.range r,
      (GoldenAnalyticMoment.weight ((r : ZMod 5)*m j) (b j+m j*(t : ZMod 5)) : ZMod p) * v j)
      = ∑ j, (GoldenAnalyticMoment.weight (m j) (b j) : ZMod p) * v j := by
  apply Finset.sum_congr rfl
  intro j _
  rw [← Finset.sum_mul, signedChainRefinement r (m j) (b j) hr (hm j)]

end D5.S3.Arith.CyclotomicFields.GoldenNormChain
