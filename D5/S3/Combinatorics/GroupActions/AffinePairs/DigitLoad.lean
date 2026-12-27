/- GID: D5/S3/Combinatorics/GroupActions/AffinePairs/DigitLoad
   generality: I
   mirror-B: D5/B/S3/Combinatorics/GroupActions/AffinePairs/DigitLoad
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The binary load of a pair of quaternary words on difference classes and affine orbits. -/

import D5.S3.Combinatorics.GroupActions.AffinePairs.DifferenceOrbits
import D5.S3.Quantum.Algebra.AffineWalsh.AffineGroupOrder
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Polynomial.Basic
import Mathlib.Data.Fintype.Pi
import Mathlib.Tactic.Ring

/-!
# A binary load on pairs of words over the field with four elements

A digit is an element `u = re u + im u * ω` of the field with four elements, where `ω ^ 2 = ω + 1`.
A pair `(u, v)` of digits has the load `(re u + im u) + re v + im v`, where each of the three binary
values is read as the integer `0` or `1`. A pair of words has the sum of the loads of its digits.

* `difference_class_load`: distribution and values of the load on the pairs with a given difference.
* `affine_orbit_load`: distribution and values on an orbit of an affine group.
* `two_mul_sum_load`: the mean load is `3 n / 2` on every set of pairs that is stable under the
  simultaneous translations by constant words.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.GroupActions.AffinePairs.DigitLoad

open MulAction Polynomial QuadraticAlgebra
open DifferenceOrbits
open D5.S3.Quantum.Algebra.AffineWalsh

/-- The four digits `0`, `1`, `ω`, `ω + 1`. -/
scoped instance scalarFintype : Fintype Scalar := Fintype.ofEquiv (Fin 4) fieldDigit

/-- The load of a pair of digits. The first digit contributes the sum of its two binary coordinates
modulo two. The second digit contributes both of its binary coordinates. -/
def digitLoad (u v : Scalar) : ℕ := (u.re + u.im).val + v.re.val + v.im.val

/-- A digit is odd if exactly one of its binary coordinates is `1`. The odd digits are `1` and `ω`.
-/
def oddDigit (u : Scalar) : ℕ := (u.re + u.im).val

variable {ι : Type*} [Fintype ι]

/-- The load of a pair of words is the sum of the loads of the pairs of digits. -/
def load (p : (ι → Scalar) × (ι → Scalar)) : ℕ := ∑ i, digitLoad (p.1 i) (p.2 i)

/-- The number of odd digits of a word. -/
def oddCount (d : ι → Scalar) : ℕ := ∑ i, oddDigit (d i)

/-- The polynomial `t ^ s * (3 + t ^ 2) ^ s * (1 + 3 * t ^ 2) ^ (n - s)`. -/
noncomputable def loadPolynomial (n s : ℕ) : ℕ[X] :=
  X ^ s * (3 + X ^ 2) ^ s * (1 + 3 * X ^ 2) ^ (n - s)

private theorem oddDigit_cases (e : Scalar) : oddDigit e = 0 ∨ oddDigit e = 1 := by
  revert e; decide +kernel

private theorem oddCount_le (d : ι → Scalar) : oddCount d ≤ Fintype.card ι :=
  (Finset.sum_le_sum fun i _ => show oddDigit (d i) ≤ 1 by
    have := oddDigit_cases (d i); omega).trans_eq (by simp)

private theorem digitLoad_values (e : Scalar) :
    Multiset.map (fun u => digitLoad u (u - e)) Finset.univ.val =
      if oddDigit e = 0 then {0, 2, 2, 2} else {1, 1, 1, 3} := by
  revert e; decide +kernel

private theorem digit_polynomial (e : Scalar) :
    ∑ u : Scalar, (X : ℕ[X]) ^ digitLoad u (u - e) = loadPolynomial 1 (oddDigit e) := by
  have h : ∑ u : Scalar, (X : ℕ[X]) ^ digitLoad u (u - e) =
      (Multiset.map (fun k => X ^ k)
        (Multiset.map (fun u => digitLoad u (u - e)) Finset.univ.val)).sum := by
    rw [Multiset.map_map]; rfl
  rw [h, digitLoad_values, loadPolynomial]
  rcases oddDigit_cases e with h | h
  · rw [h, ite_eq_left rfl]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton]
    ring
  · rw [h, ite_eq_right one_ne_zero]
    simp only [Multiset.insert_eq_cons, Multiset.map_cons, Multiset.map_singleton,
      Multiset.sum_cons, Multiset.sum_singleton]
    ring

private theorem prod_loadPolynomial (d : ι → Scalar) :
    ∏ i, loadPolynomial 1 (oddDigit (d i)) = loadPolynomial (Fintype.card ι) (oddCount d) := by
  have h : ∀ i, loadPolynomial 1 (oddDigit (d i)) =
      (X * (3 + X ^ 2)) ^ oddDigit (d i) * (1 + 3 * X ^ 2) ^ (1 - oddDigit (d i)) := fun i => by
    rw [loadPolynomial, mul_pow]
  have h1 : ∑ i, (1 - oddDigit (d i)) = Fintype.card ι - oddCount d := by
    refine Nat.eq_sub_of_add_eq ?_
    rw [oddCount, ← Finset.sum_add_distrib]
    refine (Finset.sum_congr rfl fun i _ => ?_).trans (Finset.card_eq_sum_ones _).symm
    have := oddDigit_cases (d i); omega
  rw [Finset.prod_congr rfl fun i _ => h i, Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum,
    Finset.prod_pow_eq_pow_sum, h1, loadPolynomial, mul_pow]
  rfl

private theorem digitLoad_two (u e : Scalar) :
    digitLoad u (u - e) = oddDigit e + 2 * if digitLoad u (u - e) = oddDigit e then 0 else 1 := by
  revert u e; decide +kernel

private theorem exists_digit (e : Scalar) (b : Bool) :
    ∃ u, digitLoad u (u - e) = oddDigit e + if b then 2 else 0 := by
  revert b e; decide +kernel

/-- Let `d` be a word with `n` digits, of which `s` are odd. Over all words `x`, the load of the
pair `(x, x - d)` has the generating polynomial
`t ^ s * (3 + t ^ 2) ^ s * (1 + 3 * t ^ 2) ^ (n - s)`. The load takes exactly the values
`s, s + 2, …, s + 2 * n`. -/
theorem difference_class_load [DecidableEq ι] (d : ι → Scalar) :
    ∑ x : ι → Scalar, (X : ℕ[X]) ^ load (x, x - d) =
        loadPolynomial (Fintype.card ι) (oddCount d) ∧
      Set.range (fun x : ι → Scalar => load (x, x - d)) =
        {v | ∃ j ≤ Fintype.card ι, v = oddCount d + 2 * j} := by
  constructor
  · have h : ∀ x : ι → Scalar, (X : ℕ[X]) ^ load (x, x - d) =
        ∏ i, X ^ digitLoad (x i) (x i - d i) := fun x => by
      rw [Finset.prod_pow_eq_pow_sum]; rfl
    rw [Finset.sum_congr rfl fun x _ => h x,
      ← Fintype.prod_sum fun i u => (X : ℕ[X]) ^ digitLoad u (u - d i),
      Finset.prod_congr rfl fun i _ => digit_polynomial (d i), prod_loadPolynomial]
  · ext v
    constructor
    · rintro ⟨x, rfl⟩
      refine ⟨∑ i, if digitLoad (x i) (x i - d i) = oddDigit (d i) then 0 else 1, ?_, ?_⟩
      · refine (Finset.sum_le_sum fun i _ => ?_).trans_eq (Finset.card_eq_sum_ones _).symm
        split_ifs <;> omega
      · rw [oddCount, Finset.mul_sum, ← Finset.sum_add_distrib]
        exact Finset.sum_congr rfl fun i _ => digitLoad_two (x i) (d i)
    · rintro ⟨j, hj, rfl⟩
      obtain ⟨J, -, hJ⟩ := Finset.exists_subset_card_eq
        (s := (Finset.univ : Finset ι)) (n := j) hj
      choose f hf using exists_digit
      refine ⟨fun i => f (d i) (decide (i ∈ J)), ?_⟩
      change ∑ i, digitLoad (f (d i) (decide (i ∈ J))) (f (d i) (decide (i ∈ J)) - d i) = _
      simp only [hf, decide_eq_true_eq, Finset.sum_add_distrib]
      rw [oddCount, Finset.sum_ite_mem, Finset.univ_inter, Finset.sum_const, hJ, smul_eq_mul,
        mul_comm j]

/-- Let a group `H` act on words by automorphisms of the additive group, and let `O` be the orbit of
the pair `w` under the maps `x ↦ h • x + t`. The generating polynomial of the load on `O` is the sum
of the polynomials for the differences in the `H`-orbit of `w.1 - w.2`. The load takes on `O`
exactly the values `s + 2 * j`, where `s` is the number of odd digits of such a difference and
`j ≤ n`. -/
theorem affine_orbit_load [DecidableEq ι] (H : Type*) [Group H] [DistribMulAction H (ι → Scalar)]
    (w : (ι → Scalar) × (ι → Scalar)) :
    open Classical in
    ∑ p : (ι → Scalar) × (ι → Scalar) with p ∈ orbit (affineGroup H (ι → Scalar)) w,
        (X : ℕ[X]) ^ load p =
      ∑ e : ι → Scalar with e ∈ orbit H (w.1 - w.2),
        loadPolynomial (Fintype.card ι) (oddCount e) ∧
    load '' orbit (affineGroup H (ι → Scalar)) w =
      {v | ∃ e ∈ orbit H (w.1 - w.2), ∃ j ≤ Fintype.card ι, v = oddCount e + 2 * j} := by
  classical
  obtain ⟨x₀, y₀⟩ := w
  constructor
  · rw [Finset.sum_congr rfl fun e _ => (difference_class_load e).1.symm, ← Finset.sum_product']
    symm
    refine Finset.sum_nbij' (fun q => (q.2, q.2 - q.1)) (fun p => (p.1 - p.2, p.1))
      ?_ ?_ ?_ ?_ ?_
    · rintro ⟨e, x⟩ h
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at h ⊢
      rw [mem_orbit_pair_iff, sub_sub_cancel]
      exact h
    · rintro ⟨x, y⟩ h
      simp only [Finset.mem_product, Finset.mem_filter, Finset.mem_univ, true_and, and_true] at h ⊢
      exact (mem_orbit_pair_iff H _ _ _ _).1 h
    · rintro ⟨e, x⟩ _
      simp only [sub_sub_cancel]
    · rintro ⟨x, y⟩ _
      simp only [sub_sub_cancel]
    · rintro ⟨e, x⟩ _; rfl
  · ext v
    constructor
    · rintro ⟨⟨x, y⟩, h, rfl⟩
      refine ⟨x - y, (mem_orbit_pair_iff H _ _ _ _).1 h, ?_⟩
      have h1 : load (x, x - (x - y)) ∈ Set.range fun z : ι → Scalar => load (z, z - (x - y)) :=
        ⟨x, rfl⟩
      rwa [(difference_class_load _).2, sub_sub_cancel] at h1
    · rintro ⟨e, he, h⟩
      have h1 : v ∈ Set.range fun x : ι → Scalar => load (x, x - e) := by
        rw [(difference_class_load e).2]; exact h
      obtain ⟨x, hx⟩ := h1
      refine ⟨(x, x - e), ?_, hx⟩
      rw [mem_orbit_pair_iff, sub_sub_cancel]
      exact he

private theorem sum_digitLoad (a b : Scalar) : ∑ u : Scalar, digitLoad (a + u) (b + u) = 6 := by
  revert a b; decide +kernel

/-- Let `S` be a finite set of pairs of words with `n` digits. If `S` contains with a pair
`(x, y)` every pair `(x + u, y + u)` with a constant word `u`, then the mean of the load on `S` is
`3 * n / 2`. This applies to every orbit of a group of permutations of the pairs that contains
these translations. -/
theorem two_mul_sum_load (S : Finset ((ι → Scalar) × (ι → Scalar)))
    (hS : ∀ u : Scalar, ∀ p ∈ S, (p.1 + fun _ => u, p.2 + fun _ => u) ∈ S) :
    2 * ∑ p ∈ S, load p = 3 * Fintype.card ι * S.card := by
  have hshift : ∀ u : Scalar,
      ∑ p ∈ S, load (p.1 + fun _ => u, p.2 + fun _ => u) = ∑ p ∈ S, load p := fun u => by
    refine Finset.sum_bij' (fun p _ => (p.1 + fun _ => u, p.2 + fun _ => u))
      (fun p _ => (p.1 + fun _ => -u, p.2 + fun _ => -u)) (fun p hp => hS u p hp)
      (fun p hp => hS (-u) p hp) (fun p _ => ?_) (fun p _ => ?_) fun p _ => rfl
    · refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · exact add_neg_cancel_right (p.1 i) u
      · exact add_neg_cancel_right (p.2 i) u
    · refine Prod.ext (funext fun i => ?_) (funext fun i => ?_)
      · exact neg_add_cancel_right (p.1 i) u
      · exact neg_add_cancel_right (p.2 i) u
  have h4 : 4 * ∑ p ∈ S, load p = 6 * Fintype.card ι * S.card := by
    calc 4 * ∑ p ∈ S, load p = ∑ _u : Scalar, ∑ p ∈ S, load p := by
          rw [Finset.sum_const, smul_eq_mul, Finset.card_univ,
            ← Fintype.card_congr fieldDigit, Fintype.card_fin]
      _ = ∑ u : Scalar, ∑ p ∈ S, load (p.1 + fun _ => u, p.2 + fun _ => u) :=
          Finset.sum_congr rfl fun u _ => (hshift u).symm
      _ = ∑ p ∈ S, ∑ i, ∑ u : Scalar, digitLoad (p.1 i + u) (p.2 i + u) := by
          rw [Finset.sum_comm]
          refine Finset.sum_congr rfl fun p _ => ?_
          rw [Finset.sum_comm]; rfl
      _ = 6 * Fintype.card ι * S.card := by
          simp only [sum_digitLoad, Finset.sum_const, Finset.card_univ, smul_eq_mul]
          ring
  rw [show 6 * Fintype.card ι * S.card = 2 * (3 * Fintype.card ι * S.card) by ring] at h4
  omega

end D5.S3.Combinatorics.GroupActions.AffinePairs.DigitLoad
