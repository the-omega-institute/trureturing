/- GID: D5/S3/Arith/Factorization/TotientSupportSumFibers
   generality: G
   mirror-B: D5/B/S3/Arith/Factorization/TotientSupportSumFibers
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.NumberTheory.Primorial, mathlib/module/Mathlib.Data.Nat.Totient, mathlib/module/Mathlib.Combinatorics.Pigeonhole]
   utility: none
   digest: A half-interval prime subset family has constant totient and large common support-sum fibers. -/

import Mathlib.NumberTheory.Primorial
import Mathlib.Data.Nat.Totient
import Mathlib.Combinatorics.Pigeonhole
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Linarith

set_option autoImplicit false

open Finset
open scoped BigOperators

namespace D5.S3.Arith.Factorization.TotientSupportSumFibers

/-- The primes in the upper half of the interval up to `2*m`. -/
def upperPrimes (m : ℕ) : Finset ℕ :=
  Nat.primesLE (2*m) \ Nat.primesLE m

private theorem mem_upperPrimes {m p : ℕ} :
    p ∈ upperPrimes m ↔ p.Prime ∧ m < p ∧ p ≤ 2*m := by
  simp only [upperPrimes, mem_sdiff, Nat.mem_primesLE]
  constructor
  · rintro ⟨⟨hu, hp⟩, hnot⟩
    exact ⟨hp, lt_of_not_ge (fun h => hnot ⟨h, hp⟩), hu⟩
  · rintro ⟨hp, hl, hu⟩
    exact ⟨⟨hu, hp⟩, fun h => (not_le_of_gt hl) h.1⟩

private theorem upper_disjoint (m : ℕ) : Disjoint (Nat.primesLE m) (upperPrimes m) :=
  disjoint_sdiff_self_right

/-- Any prime factor of `p-1` for an upper-half prime is a lower-half prime. -/
private theorem predecessor_support {m p : ℕ} (hm : 3 ≤ m) (hp : p ∈ upperPrimes m) :
    (p - 1).primeFactors ⊆ Nat.primesLE m := by
  obtain ⟨hpPrime, hpLower, hpUpper⟩ := mem_upperPrimes.mp hp
  intro q hq
  obtain ⟨hqPrime, hqDvd, _⟩ := Nat.mem_primeFactors.mp hq
  have hpOdd : p % 2 = 1 := hpPrime.eq_two_or_odd.resolve_left (by omega)
  have hsplit : p - 1 = 2 * ((p - 1) / 2) := by omega
  rw [hsplit] at hqDvd
  rcases hqPrime.dvd_mul.mp hqDvd with htwo | hhalf
  · have heq := (Nat.prime_dvd_prime_iff_eq hqPrime Nat.prime_two).mp htwo
    exact Nat.mem_primesLE.mpr ⟨by omega, hqPrime⟩
  · have hpos : 0 < (p - 1) / 2 := by omega
    have hle := Nat.le_of_dvd hpos hhalf
    exact Nat.mem_primesLE.mpr ⟨by omega, hqPrime⟩

private theorem predecessor_prod_pos {m : ℕ} {S : Finset ℕ} (hS : S ⊆ upperPrimes m) :
    0 < ∏ p ∈ S, (p - 1) :=
  Finset.prod_pos fun _p hp => Nat.sub_pos_of_lt (mem_upperPrimes.mp (hS hp)).1.one_lt

private theorem predecessor_prod_support {m : ℕ} (hm : 3 ≤ m) {S : Finset ℕ}
    (hS : S ⊆ upperPrimes m) :
    (∏ p ∈ S, (p - 1)).primeFactors ⊆ Nat.primesLE m := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S hp ih =>
    have hpR := hS (mem_insert_self p S)
    have hSR : S ⊆ upperPrimes m := fun q hq => hS (mem_insert_of_mem hq)
    rw [prod_insert hp, Nat.primeFactors_mul
      (Nat.sub_ne_zero_of_lt (mem_upperPrimes.mp hpR).1.one_lt)
      (predecessor_prod_pos hSR).ne']
    exact union_subset (predecessor_support hm hpR) (ih hSR)

/-- The subset family, grouping the radical before the remaining factor. -/
private def family (B m : ℕ) (A : Finset ℕ) : ℕ :=
  (primorial m * ∏ p ∈ A, p) * (B * ∏ p ∈ upperPrimes m \ A, (p - 1))

/-- Common totient of the family. -/
def commonTotient (B m : ℕ) : ℕ :=
  B * (primorial m).totient * ∏ p ∈ upperPrimes m, (p - 1)

private theorem radical_pos {m : ℕ} {A : Finset ℕ} (hA : A ⊆ upperPrimes m) :
    0 < primorial m * ∏ p ∈ A, p :=
  Nat.mul_pos (primorial_pos _) (Finset.prod_pos fun _p hp => (mem_upperPrimes.mp (hA hp)).1.pos)

private theorem family_primeFactors {B m : ℕ} (hm : 3 ≤ m) (hB : 0 < B)
    (hBs : B.primeFactors ⊆ Nat.primesLE m) {A : Finset ℕ}
    (hA : A ⊆ upperPrimes m) :
    (family B m A).primeFactors = Nat.primesLE m ∪ A := by
  have hprod : 0 < ∏ p ∈ A, p :=
    Finset.prod_pos fun _p hp => (mem_upperPrimes.mp (hA hp)).1.pos
  have hrest := predecessor_prod_pos (m := m) (S := upperPrimes m \ A) sdiff_subset
  have hs := predecessor_prod_support hm (S := upperPrimes m \ A) sdiff_subset
  unfold family
  rw [Nat.primeFactors_mul (radical_pos hA).ne' (Nat.mul_pos hB hrest).ne',
    Nat.primeFactors_mul (primorial_pos m).ne' hprod.ne',
    Nat.primeFactors_mul hB.ne' hrest.ne', primeFactors_primorial,
    Nat.primeFactors_prod (fun _p hp => (mem_upperPrimes.mp (hA hp)).1)]
  exact union_eq_left.mpr (union_subset (hBs.trans subset_union_left) (hs.trans subset_union_left))

private theorem family_injOn {B m : ℕ} (hm : 3 ≤ m) (hB : 0 < B)
    (hBs : B.primeFactors ⊆ Nat.primesLE m) :
    Set.InjOn (family B m) (↑(upperPrimes m).powerset : Set (Finset ℕ)) := by
  intro A hA C hC heq
  have hAs := mem_powerset.mp (Finset.mem_coe.mp hA)
  have hCs := mem_powerset.mp (Finset.mem_coe.mp hC)
  have hs := congrArg Nat.primeFactors heq
  rw [family_primeFactors hm hB hBs hAs, family_primeFactors hm hB hBs hCs] at hs
  ext p
  have hiff : p ∈ Nat.primesLE m ∪ A ↔ p ∈ Nat.primesLE m ∪ C := by rw [hs]
  have hdisj : ∀ {D : Finset ℕ}, D ⊆ upperPrimes m → p ∈ D → p ∉ Nat.primesLE m :=
    fun hD hp hq => (Finset.disjoint_left.mp (upper_disjoint m)) hq (hD hp)
  simp only [mem_union] at hiff
  exact ⟨fun hp => (hiff.mp (Or.inr hp)).resolve_left (hdisj hAs hp),
    fun hp => (hiff.mpr (Or.inr hp)).resolve_left (hdisj hCs hp)⟩

private theorem family_totient {B m : ℕ} (hm : 3 ≤ m) (hB : 0 < B)
    (hBs : B.primeFactors ⊆ Nat.primesLE m) {A : Finset ℕ}
    (hA : A ⊆ upperPrimes m) :
    (family B m A).totient = commonTotient B m := by
  have hd := (upper_disjoint m).mono_right hA
  have h := Nat.totient_mul_prod_primeFactors (family B m A)
  rw [family_primeFactors hm hB hBs hA, Finset.prod_union hd, Finset.prod_union hd,
    ← primorial_eq_prod_primesLE] at h
  have hP := Nat.totient_mul_prod_primeFactors (primorial m)
  rw [primeFactors_primorial, ← primorial_eq_prod_primesLE] at hP
  have hpartition := Finset.prod_sdiff (f := fun p : ℕ => p - 1) hA
  apply Nat.eq_of_mul_eq_mul_right (radical_pos hA)
  calc
    (family B m A).totient * (primorial m * ∏ p ∈ A, p) =
        family B m A * ((∏ p ∈ Nat.primesLE m, (p - 1)) * ∏ p ∈ A, (p - 1)) := h
    _ = (B * (primorial m * ∏ p ∈ Nat.primesLE m, (p - 1))) *
        ((∏ p ∈ upperPrimes m \ A, (p - 1)) * ∏ p ∈ A, (p - 1)) *
        (∏ p ∈ A, p) := by unfold family; ring
    _ = commonTotient B m * (primorial m * ∏ p ∈ A, p) := by
      rw [← hP, hpartition]
      unfold commonTotient
      ring



/-- Sum over distinct prime divisors, with natural subtraction. -/
def supportSum (n : ℕ) : ℕ :=
  ∑ p ∈ n.primeFactors, (p - 1)

private theorem family_composite {B m : ℕ} (hm : 3 ≤ m) (hB : 0 < B)
    (hBs : B.primeFactors ⊆ Nat.primesLE m) {A : Finset ℕ} (hA : A ⊆ upperPrimes m) :
    4 ≤ family B m A ∧ ¬ (family B m A).Prime := by
  have h := family_primeFactors hm hB hBs hA
  have h2 : 2 ∈ (family B m A).primeFactors := by
    rw [h]
    exact mem_union_left A (Nat.mem_primesLE.mpr ⟨by omega, Nat.prime_two⟩)
  have h3 : 3 ∈ (family B m A).primeFactors := by
    rw [h]
    exact mem_union_left A (Nat.mem_primesLE.mpr ⟨hm, Nat.prime_three⟩)
  have hn : ¬ (family B m A).Prime := by
    intro hprime
    rw [hprime.primeFactors, mem_singleton] at h2 h3
    omega
  have hle : 3 ≤ family B m A := Nat.le_of_mem_primeFactors h3
  refine ⟨?_, hn⟩
  by_contra! hlt
  have heq : family B m A = 3 := by omega
  exact hn (heq ▸ Nat.prime_three)

private theorem family_supportSum_lt {B m : ℕ} (hm : 3 ≤ m) (hB : 0 < B)
    (hBs : B.primeFactors ⊆ Nat.primesLE m) {A : Finset ℕ} (hA : A ⊆ upperPrimes m) :
    supportSum (family B m A) < (2*m)^2 := by
  have hsupport := family_primeFactors hm hB hBs hA
  have hp : ∀ p ∈ (family B m A).primeFactors, 1 ≤ p ∧ p ≤ 2*m := by
    intro p hp
    rw [hsupport, mem_union] at hp
    rcases hp with hp | hp
    · obtain ⟨hle, hprime⟩ := Nat.mem_primesLE.mp hp
      exact ⟨hprime.one_le, by omega⟩
    · obtain ⟨hprime, _, hle⟩ := mem_upperPrimes.mp (hA hp)
      exact ⟨hprime.one_le, hle⟩
  have hcard : (family B m A).primeFactors.card ≤ 2*m := by
    have hsub : (family B m A).primeFactors ⊆ Icc 1 (2*m) :=
      fun p hmem => mem_Icc.mpr (hp p hmem)
    simpa using card_le_card hsub
  have hsum : supportSum (family B m A) ≤ (family B m A).primeFactors.card * (2*m - 1) := by
    unfold supportSum
    simpa [nsmul_eq_mul] using
      (Finset.sum_le_card_nsmul _ (fun p : ℕ => p - 1) (2*m - 1)
        (fun p hmem => Nat.sub_le_sub_right (hp p hmem).2 1))
  calc
    supportSum (family B m A) ≤ (2*m) * (2*m - 1) :=
      hsum.trans (Nat.mul_le_mul_right _ hcard)
    _ < (2*m)^2 := by
      rw [pow_two]
      exact Nat.mul_lt_mul_of_pos_left (by omega) (by omega)

/-- A support-sum fiber containing at least K distinct constructed integers. -/
theorem exists_large_fiber {B m K : ℕ} (hm : 3 ≤ m) (hB : 0 < B)
    (hBs : B.primeFactors ⊆ Nat.primesLE m)
    (hcount : (2*m)^2 * K ≤ 2^(upperPrimes m).card) :
    ∃ s : ℕ, s < (2*m)^2 ∧ ∃ W : Finset ℕ, K ≤ W.card ∧
      ∀ n ∈ W, 4 ≤ n ∧ ¬ n.Prime ∧ n.totient = commonTotient B m ∧ supportSum n = s := by
  have hmaps : ∀ A ∈ (upperPrimes m).powerset,
      supportSum (family B m A) ∈ range ((2*m)^2) :=
    fun A hA => mem_range.mpr (family_supportSum_lt hm hB hBs (mem_powerset.mp hA))
  have hnonempty : (range ((2*m)^2)).Nonempty :=
    ⟨0, mem_range.mpr (pow_pos (by omega) _)⟩
  have hc : (range ((2*m)^2)).card * K ≤ (upperPrimes m).powerset.card := by simpa using hcount
  obtain ⟨s, hs, hfiber⟩ := Finset.exists_le_card_fiber_of_mul_le_card_of_maps_to hmaps hnonempty hc
  let C := (upperPrimes m).powerset.filter (fun A => supportSum (family B m A) = s)
  have hCsub : C ⊆ (upperPrimes m).powerset := filter_subset _ _
  have hI : Set.InjOn (family B m) (↑C : Set (Finset ℕ)) :=
    (family_injOn hm hB hBs).mono (by
      intro A hA
      exact Finset.mem_coe.mpr (hCsub (Finset.mem_coe.mp hA)))
  refine ⟨s, mem_range.mp hs, C.image (family B m), ?_, ?_⟩
  · rw [Finset.card_image_of_injOn hI]
    exact hfiber
  · intro n hn
    obtain ⟨A, hA, rfl⟩ := mem_image.mp hn
    obtain ⟨hAp, hsum⟩ := mem_filter.mp hA
    have hAs := mem_powerset.mp hAp
    obtain ⟨hge, hnprime⟩ := family_composite hm hB hBs hAs
    exact ⟨hge, hnprime, family_totient hm hB hBs hAs, hsum⟩

/-- The common totient dominates the base since all remaining factors are positive. -/
theorem le_commonTotient {B m : ℕ} : B ≤ commonTotient B m := by
  unfold commonTotient
  have hP : 1 ≤ (primorial m).totient := Nat.totient_pos.mpr (primorial_pos m)
  have hR : 1 ≤ ∏ p ∈ upperPrimes m, (p - 1) := predecessor_prod_pos (subset_refl _)
  calc
    B = B * 1 * 1 := by simp
    _ ≤ _ := Nat.mul_le_mul (Nat.mul_le_mul_left _ hP) hR

end D5.S3.Arith.Factorization.TotientSupportSumFibers
