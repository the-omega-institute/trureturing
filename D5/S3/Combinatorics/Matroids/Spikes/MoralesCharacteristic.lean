/- GID: D5/S3/Combinatorics/Matroids/Spikes/MoralesCharacteristic
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Matroids/Spikes/MoralesCharacteristic
   mirror-E: none(waiver:algebraic-inference)
   anchors: []
   utility: none
   digest: Dependent transversals of a rank-one perturbation force characteristic two. -/

import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.CharP.Basic
import Mathlib.Algebra.Module.BigOperators
import Mathlib.Data.Fintype.BigOperators
import Mathlib.LinearAlgebra.LinearIndependent.Defs
import Mathlib.Tactic.LinearCombination

open scoped BigOperators

namespace MoralesCharacteristic

variable {K V : Type*} [Field K] [AddCommGroup V] [Module K V]

/-- A rank-one update of an independent family is independent precisely when
the scalar `1 + ∑ i, d i * r i` is nonzero. -/
theorem linearIndependent_rankOne_iff {I : Type*} [Fintype I]
    {b : I → V} (hb : LinearIndependent K b) {r : I → K} {t : V}
    (ht : (∑ i, r i • b i) = t) (d : I → K) :
    LinearIndependent K (fun i => b i + d i • t) ↔
      (1 : K) + (∑ i, d i * r i) ≠ 0 := by
  have sum_update (g : I → K) :
      (∑ i, g i • (b i + d i • t)) =
        (∑ i, g i • b i) + (∑ i, g i * d i) • t := by
    simp_rw [smul_add, smul_smul, Finset.sum_add_distrib, Finset.sum_smul]
  constructor
  · intro hindependent hscalar
    have hrelation : (∑ i, r i • (b i + d i • t)) = 0 := by
      rw [sum_update, ht]
      simp_rw [mul_comm (r _) (d _)]
      calc
        _ = (1 + ∑ i, d i * r i) • t := by rw [add_smul, one_smul]
        _ = 0 := by rw [hscalar, zero_smul]
    have hr := Fintype.linearIndependent_iff.mp hindependent r hrelation
    simp [hr] at hscalar
  · intro hscalar
    apply Fintype.linearIndependent_iff.mpr
    intro g hrelation
    let c := ∑ i, g i * d i
    have hcoeff (i : I) : g i + c * r i = 0 := by
      apply Fintype.linearIndependent_iff.mp hb (fun j => g j + c * r j) _ i
      simp_rw [add_smul, mul_smul]
      rw [Finset.sum_add_distrib, ← Finset.smul_sum, ht]
      exact (sum_update g).symm.trans hrelation
    have hproduct : c * (1 + ∑ i, d i * r i) = 0 := by
      calc
        c * (1 + ∑ i, d i * r i) = ∑ i, (g i + c * r i) * d i := by
          simp_rw [add_mul, Finset.sum_add_distrib, mul_assoc, mul_comm (r _) (d _)]
          rw [← Finset.mul_sum, mul_add, mul_one]
        _ = 0 := by simp [hcoeff]
    have hc : c = 0 := (mul_eq_zero.mp hproduct).resolve_right hscalar
    intro i
    simpa [hc] using hcoeff i

/-- Dependence of the three whole-pair switches and the all-`a` switch forces
characteristic two in the all-`b` coordinates. -/
theorem ringChar_eq_two_of_allB_switches
    {b : (Fin 3 × Bool) → V} (hb : LinearIndependent K b)
    {r : (Fin 3 × Bool) → K} {t : V} (ht : (∑ i, r i • b i) = t)
    (x : (Fin 3 × Bool) → K)
    (hPair : ∀ j : Fin 3, ¬ LinearIndependent K
      (fun i : Fin 3 × Bool => if i.1 = j then b i + x i • t else b i))
    (hAll : ¬ LinearIndependent K (fun i => b i + x i • t)) :
    ringChar K = 2 := by
  let pairSum (j : Fin 3) := ∑ ε : Bool, x (j, ε) * r (j, ε)
  have pair_eq (j : Fin 3) : 1 + pairSum j = 0 := by
    let d (i : Fin 3 × Bool) := if i.1 = j then x i else 0
    have hSwitch : ¬ LinearIndependent K (fun i => b i + d i • t) := by
      have hfamily (i : Fin 3 × Bool) :
          b i + d i • t = if i.1 = j then b i + x i • t else b i := by
        by_cases hi : i.1 = j <;> simp [d, hi]
      simpa only [hfamily] using hPair j
    have hz := not_ne_iff.mp (fun h => hSwitch ((linearIndependent_rankOne_iff hb ht d).mpr h))
    have hsum : (∑ i, d i * r i) = pairSum j := by
      rw [Fintype.sum_prod_type, Finset.sum_eq_single j]
      · simp [d, pairSum]
      · intro k _ hkj
        simp [d, hkj]
      · simp
    rwa [hsum] at hz
  have all_eq : 1 + (∑ j : Fin 3, pairSum j) = 0 := by
    have hz := not_ne_iff.mp (fun h => hAll ((linearIndependent_rankOne_iff hb ht x).mpr h))
    rw [Fintype.sum_prod_type] at hz
    exact hz
  rw [Fin.sum_univ_three] at all_eq
  have hTwo : (2 : K) = 0 := by
    linear_combination pair_eq 0 + pair_eq 1 + pair_eq 2 - all_eq
  exact CharP.ringChar_of_prime_eq_zero Nat.prime_two (by simpa using hTwo)

end MoralesCharacteristic
