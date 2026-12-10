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
import Mathlib.LinearAlgebra.Matrix.NonsingularInverse
import Mathlib.LinearAlgebra.Matrix.SchurComplement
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
  classical
  let A : Matrix I I K := 1 + Matrix.replicateCol Unit r * Matrix.replicateRow Unit d
  let f := Fintype.linearCombination K b
  have hf : Function.Injective f := linearIndependent_iff_injective_fintypeLinearCombination.mp hb
  have hcols : f ∘ A.col = fun i => b i + d i • t := by
    funext i
    have hcol : A.col i = Pi.single i 1 + d i • r := by
      ext j
      simp [A, Matrix.col, Matrix.one_apply, Matrix.mul_apply, Pi.single_apply, eq_comm, mul_comm]
    rw [Function.comp_apply, hcol, map_add, map_smul]
    change Fintype.linearCombination K b (Pi.single i 1) +
      d i • Fintype.linearCombination K b r = _
    rw [Fintype.linearCombination_apply_single, one_smul, Fintype.linearCombination_apply, ht]
  have hdet : A.det = 1 + ∑ i, d i * r i :=
    Matrix.det_one_add_replicateCol_mul_replicateRow (ι := Unit) r d
  rw [← hcols, f.linearIndependent_iff_of_injOn hf.injOn, Matrix.linearIndependent_col_iff_isUnit,
    Matrix.isUnit_iff_isUnit_det, isUnit_iff_ne_zero, hdet]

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
