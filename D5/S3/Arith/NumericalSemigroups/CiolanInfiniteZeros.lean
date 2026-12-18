/- GID: D5/S3/Arith/NumericalSemigroups/CiolanInfiniteZeros
   generality: G
   mirror-B: D5/B/S3/Arith/NumericalSemigroups/CiolanInfiniteZeros
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Arith/NumericalSemigroups/CiolanInfiniteZeros.claim; result=D5/S3/Arith/NumericalSemigroups/CiolanInfiniteZeros.result; claim=D5/S3/Arith/NumericalSemigroups/CiolanInfiniteZeros.claim
   digest: The Ciolan infinite-zero suggestion fails for a parametric family of numerical semigroups. -/

import D5.S3.Arith.NumericalSemigroups.NumericalSemigroupPolynomial
import Mathlib.Algebra.Group.Submonoid.Finsupp
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots

noncomputable section

namespace D5.S3.Arith.NumericalSemigroups.CiolanInfiniteZeros

open Finset PowerSeries
open D5.S1.Recurrence.Witt.PrimitiveEulerLedger
open NumericalSemigroupPolynomial

attribute [local instance] Classical.propDecidable

/-- The additive submonoid with the indicated three generators. -/
private def generated (a b c : ℕ) : AddSubmonoid ℕ :=
  AddSubmonoid.closure (Set.range (![a, b, c] : Fin 3 → ℕ))

private theorem mem_generated {a b c n : ℕ} :
    n ∈ generated a b c ↔ ∃ r s t : ℕ, n = a * r + b * s + c * t := by
  rw [generated, AddSubmonoid.mem_closure_range_iff_of_fintype]
  constructor
  · rintro ⟨m, hm⟩
    exact ⟨m 0, m 1, m 2, by simpa [Fin.sum_univ_three, mul_comm] using hm⟩
  · rintro ⟨r, s, t, hn⟩
    exact ⟨![r, s, t], by simpa [Fin.sum_univ_three, mul_comm] using hn⟩

/-- The auxiliary semigroup ⟨3, 4, 5⟩. -/
def T : AddSubmonoid ℕ := generated 3 4 5

/-- The family ⟨3, 4k, 5k⟩. -/
def S (k : ℕ) : AddSubmonoid ℕ := generated 3 (4 * k) (5 * k)

private theorem mem_T (n : ℕ) : n ∈ T ↔ n = 0 ∨ 3 ≤ n := by
  rw [T, mem_generated]
  constructor
  · rintro ⟨r, s, t, hn⟩
    by_cases hr : r = 0 <;> by_cases hs : s = 0 <;> by_cases ht : t = 0 <;> omega
  · rintro (rfl | hn)
    · exact ⟨0, 0, 0, rfl⟩
    · have hr := Nat.mod_lt n (by decide : 0 < 3)
      have hquot := Nat.mod_add_div n 3
      rcases (show n % 3 = 0 ∨ n % 3 = 1 ∨ n % 3 = 2 by omega) with h | h | h
      · exact ⟨n / 3, 0, 0, by omega⟩
      · exact ⟨n / 3 - 1, 1, 0, by omega⟩
      · exact ⟨n / 3 - 1, 0, 1, by omega⟩

/-- Reduction of the coefficient of 3 modulo k gives the residue decomposition. -/
private theorem mem_S_iff (k n : ℕ) (hk : 0 < k) :
    n ∈ S k ↔ ∃ a < k, ∃ t ∈ T, n = 3 * a + k * t := by
  rw [S, mem_generated]
  constructor
  · rintro ⟨r, s, t, rfl⟩
    refine ⟨r % k, Nat.mod_lt _ hk, 3 * (r / k) + 4 * s + 5 * t, ?_, ?_⟩
    · exact mem_generated.mpr ⟨r / k, s, t, rfl⟩
    · conv_lhs => rw [← Nat.mod_add_div r k]
      ring
  · rintro ⟨a, _, t, ht, rfl⟩
    obtain ⟨r, s, u, rfl⟩ := mem_generated.mp ht
    exact ⟨a + k * r, s, u, by ring⟩

private theorem residue_modEq (k a t : ℕ) : 3 * a + k * t ≡ 3 * a [MOD k] := by
  exact Nat.ModEq.rfl.add (Nat.modEq_zero_iff_dvd.mpr (dvd_mul_right k t))

/-- The residue decomposition is disjoint, with a unique parameter within each class. -/
private theorem residue_unique {k a b t u : ℕ} (hk : Nat.Coprime k 3)
    (ha : a < k) (hb : b < k) (h : 3 * a + k * t = 3 * b + k * u) :
    a = b ∧ t = u := by
  have hm : 3 * a ≡ 3 * b [MOD k] := by
    calc
      3 * a ≡ 3 * a + k * t [MOD k] := (residue_modEq k a t).symm
      _ ≡ 3 * b [MOD k] := h ▸ residue_modEq k b u
  have hab := Nat.ModEq.cancel_left_of_coprime hk hm
  have he : a = b := by simpa [Nat.ModEq, Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] using hab
  subst b
  exact ⟨rfl, Nat.eq_of_mul_eq_mul_left (Nat.zero_lt_of_lt ha) (Nat.add_left_cancel h)⟩

private theorem ne_zero_of_coprime_three {k : ℕ} (hc : Nat.Coprime k 3) : k ≠ 0 := by
  rintro rfl
  exact (by decide : ¬ Nat.Coprime 0 3) hc

/-- The family has conductor at most 6 * k. -/
theorem mem_S_of_large {k n : ℕ} (hc : Nat.Coprime k 3)
    (hn : 6 * k ≤ n) : n ∈ S k := by
  have hk := (ne_zero_of_coprime_three hc).pos
  let residue (a : Fin k) : Fin k := ⟨(3 * a.val) % k, Nat.mod_lt _ hk⟩
  have hinj : Function.Injective residue := by
    intro a b h
    have hm : 3 * a.val ≡ 3 * b.val [MOD k] := congrArg Fin.val h
    have hab := Nat.ModEq.cancel_left_of_coprime hc hm
    exact Fin.ext (by simpa [Nat.ModEq, Nat.mod_eq_of_lt a.isLt, Nat.mod_eq_of_lt b.isLt] using hab)
  obtain ⟨a, ha⟩ := Finite.surjective_of_injective hinj ⟨n % k, Nat.mod_lt _ hk⟩
  have hm : 3 * a.val ≡ n [MOD k] := congrArg Fin.val ha
  have had : 3 * a.val ≤ n := by have := a.isLt; omega
  obtain ⟨t, ht⟩ := (Nat.modEq_iff_dvd' had).mp hm
  refine (mem_S_iff k n hk).mpr ⟨a.val, a.isLt, t, (mem_T t).mpr (Or.inr ?_), by omega⟩
  by_contra! ht'
  have hmul := Nat.mul_le_mul_left k (show t ≤ 2 by omega)
  have := a.isLt
  omega

private def basePolynomial : Polynomial ℤ := 1 - Polynomial.X + Polynomial.X ^ 3

private theorem polynomial_T : semigroupPolynomial T 3 = basePolynomial := by
  classical
  have h : (range 3).filter (fun n => n ∉ T) = {1, 2} := by
    ext n
    simp only [mem_filter, mem_range, mem_T, mem_insert, mem_singleton]
    omega
  rw [semigroupPolynomial, h]
  simp [basePolynomial, sum_insert]
  ring

private theorem coeff_block (k : ℕ) (hk : k ≠ 0) (a n : ℕ) :
    coeff n (X ^ (3 * a) * expand k hk (hilbert T)) =
      if ∃ t ∈ T, n = 3 * a + k * t then 1 else 0 := by
  classical
  rw [coeff_X_pow_mul']
  by_cases ha : 3 * a ≤ n
  · rw [ite_eq_left ha, coeff_expand]
    by_cases hd : k ∣ n - 3 * a
    · rw [ite_eq_left hd]
      have ht : n = 3 * a + k * ((n - 3 * a) / k) := by
        rw [Nat.mul_div_cancel' hd, Nat.add_comm, Nat.sub_add_cancel ha]
      have he : (∃ t ∈ T, n = 3 * a + k * t) ↔ (n - 3 * a) / k ∈ T := by
        constructor
        · rintro ⟨t, hT, hn⟩
          rwa [hn, Nat.add_sub_cancel_left, Nat.mul_div_cancel_left _ hk.pos]
        · exact fun hT => ⟨_, hT, ht⟩
      simp [hilbert, he]
    · rw [ite_eq_right hd, ite_eq_right]
      rintro ⟨t, _, rfl⟩
      exact hd ⟨t, Nat.add_sub_cancel_left _ _⟩
  · rw [ite_eq_right ha, ite_eq_right]
    rintro ⟨t, _, rfl⟩
    exact ha (Nat.le_add_right _ _)

/-- Hilbert series add over the disjoint residue classes, with substitution X ↦ X^k. -/
private theorem hilbert_S (k : ℕ) (hk : k ≠ 0) (hc : Nat.Coprime k 3) :
    hilbert (S k) = (∑ a ∈ range k, X ^ (3 * a)) * expand k hk (hilbert T) := by
  classical
  ext n
  rw [sum_mul, map_sum]
  simp only [hilbert, coeff_mk] at ⊢
  -- Each summand contributes exactly one membership indicator.
  change (if n ∈ S k then 1 else 0) =
    ∑ a ∈ range k, coeff n (X ^ (3 * a) * expand k hk (hilbert T))
  simp_rw [coeff_block]
  by_cases hn : n ∈ S k
  · obtain ⟨a, ha, t, ht, he⟩ := (mem_S_iff k n hk.pos).mp hn
    rw [ite_eq_left hn, sum_eq_single_of_mem a (mem_range.mpr ha)]
    · exact (ite_eq_left (show ∃ t ∈ T, n = 3 * a + k * t from ⟨t, ht, he⟩)).symm
    · intro b hb hba
      rw [ite_eq_right]
      rintro ⟨u, _, hu⟩
      exact hba (residue_unique hc (mem_range.mp hb) ha (hu.symm.trans he)).1
  · rw [ite_eq_right hn]
    symm
    apply sum_eq_zero
    intro a ha
    rw [ite_eq_right]
    rintro ⟨t, ht, he⟩
    exact hn ((mem_S_iff k n hk.pos).mpr ⟨a, mem_range.mp ha, t, ht, he⟩)

private theorem geom_identity (k : ℕ) :
    (1 - X ^ 3 : ℤ⟦X⟧) * (∑ a ∈ range k, X ^ (3 * a)) = 1 - X ^ (3 * k) := by
  simp_rw [pow_mul]
  linear_combination -(geom_sum_mul ((X : ℤ⟦X⟧) ^ 3) k)

/-- Division-free form of the semigroup-polynomial identity for the family. -/
theorem polynomial_identity (k : ℕ) (hc : Nat.Coprime k 3) :
    let x : Polynomial ℤ := Polynomial.X
    ((1 - x ^ 3) * (1 - x ^ k)) * semigroupPolynomial (S k) (6 * k) =
      ((1 - x) * (1 - x ^ (3 * k))) * (1 - x ^ k + x ^ (3 * k)) := by
  have hk := ne_zero_of_coprime_three hc
  dsimp
  apply Polynomial.coe_injective ℤ
  simp only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one,
    Polynomial.coe_add, Polynomial.coe_pow, Polynomial.coe_X]
  have hT : (↑basePolynomial : ℤ⟦X⟧) = (1 - X) * hilbert T := by
    rw [← polynomial_T]
    exact coe_semigroupPolynomial T 3 (fun n hn => (mem_T n).mpr (Or.inr hn))
  have he : (1 - X ^ k) * expand k hk (hilbert T) =
      (1 - X ^ k + X ^ (3 * k) : ℤ⟦X⟧) := by
    have h := congrArg (expand k hk (R := ℤ)) hT.symm
    simp only [map_mul, map_sub, map_one, expand_X, basePolynomial,
      Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one, Polynomial.coe_X,
      Polynomial.coe_pow, map_add, map_pow] at h
    rw [← pow_mul, Nat.mul_comm k 3] at h
    exact h
  rw [coe_semigroupPolynomial _ _ (fun _ => mem_S_of_large hc), hilbert_S k hk hc]
  calc
    _ = ((1 - X) * ((1 - X ^ 3) * ∑ a ∈ range k, X ^ (3 * a))) *
        ((1 - X ^ k) * expand k hk (hilbert T)) := by ring
    _ = _ := by rw [geom_identity, he]

private theorem represents_mul {f g : ℤ⟦X⟧} {a b : ℕ → ℤ}
    (ha : Represents f a) (hb : Represents g b) :
    Represents (f * g) (fun n => a n + b n) := by
  intro N j hj
  have hp : ledgerProduct (fun n => a n + b n) N =
      ledgerProduct a N * ledgerProduct b N := by
    simp only [ledgerProduct, factor_add _ (Nat.succ_ne_zero _), prod_mul_distrib]
  rw [hp, coeff_mul, coeff_mul]
  apply sum_congr rfl
  intro ij hij
  have hsum : ij.1 + ij.2 = j := Finset.mem_antidiagonal.mp hij
  rw [ha N ij.1 (by omega), hb N ij.2 (by omega)]

/-- The zero-based ledger supported at just degree m+1, with paper exponent one. -/
private def single (m n : ℕ) : ℤ := if n = m then -1 else 0

private theorem represents_single (m : ℕ) :
    Represents (1 - X ^ (m + 1)) (single m) := by
  intro N j hj
  unfold ledgerProduct
  simp only [single, apply_ite (eulerFactor (_ + 1)), factor_zero _ (Nat.succ_ne_zero _),
    prod_ite_eq', mem_range]
  by_cases h : m < N
  · have hf : eulerFactor (m + 1) (-1) = 1 - X ^ (m + 1) := by
      simpa using factor_neg_nat (m + 1) (Nat.succ_ne_zero m) 1
    rw [ite_eq_left h, hf]
  · rw [ite_eq_right h, map_sub, coeff_X_pow, ite_eq_right (by omega), sub_zero]

/-- Compress the zero-based ledger onto positive degrees divisible by k. -/
private def spread (k : ℕ) (c : ℕ → ℤ) (n : ℕ) :=
  if k ∣ n + 1 then c ((n + 1) / k - 1) else 0

private theorem ledgerProduct_spread (k N : ℕ) (hk : k ≠ 0) (c : ℕ → ℤ) :
    ledgerProduct (spread k c) N = expand k hk (ledgerProduct c (N / k)) := by
  simp only [ledgerProduct, spread, apply_ite (eulerFactor (_ + 1)),
    factor_zero _ (Nat.succ_ne_zero _), ← prod_filter, map_prod]
  apply prod_bij (fun n _ => (n + 1) / k - 1)
  · intro n hn
    obtain ⟨hn, hd⟩ := mem_filter.mp hn
    have hp : 0 < (n + 1) / k := by
      have he := Nat.mul_div_cancel' hd
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz, mul_zero] at he
      omega
    have hle : (n + 1) / k ≤ N / k :=
      Nat.div_le_div_right (Nat.succ_le_of_lt (mem_range.mp hn))
    exact mem_range.mpr (by omega)
  · intro a ha b hb he
    have ha' := Nat.mul_div_cancel' (mem_filter.mp ha).2
    have hb' := Nat.mul_div_cancel' (mem_filter.mp hb).2
    have ha0 : (a + 1) / k ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at ha'
      omega
    have hb0 : (b + 1) / k ≠ 0 := by
      intro hz
      rw [hz, mul_zero] at hb'
      omega
    have he' : (a + 1) / k = (b + 1) / k := by
      calc
        _ = (a + 1) / k - 1 + 1 := (Nat.sub_add_cancel (Nat.pos_of_ne_zero ha0)).symm
        _ = (b + 1) / k - 1 + 1 := congrArg (· + 1) he
        _ = _ := Nat.sub_add_cancel (Nat.pos_of_ne_zero hb0)
    rw [he'] at ha'
    omega
  · intro i hi
    have hi' : i + 1 ≤ N / k := by simpa using hi
    have hle : k * (i + 1) ≤ N := by
      simpa [mul_comm] using (Nat.le_div_iff_mul_le hk.pos).mp hi'
    have hp : 0 < k * (i + 1) := Nat.mul_pos hk.pos (Nat.succ_pos i)
    have hs : k * (i + 1) - 1 + 1 = k * (i + 1) := Nat.sub_add_cancel hp
    have hlt := (Nat.sub_lt hp (by decide : 0 < 1)).trans_le hle
    refine ⟨k * (i + 1) - 1, mem_filter.mpr ⟨mem_range.mpr hlt, ?_⟩, ?_⟩
    · rw [hs]
      exact dvd_mul_right k (i + 1)
    · rw [hs, Nat.mul_div_cancel_left _ hk.pos]
      omega
  · intro n hn
    have hd := (mem_filter.mp hn).2
    have he := Nat.mul_div_cancel' hd
    have hpos : 0 < (n + 1) / k := by
      by_contra! hz
      rw [Nat.eq_zero_of_le_zero hz, mul_zero] at he
      omega
    rw [expand_factor k _ hk (Nat.succ_ne_zero _)]
    have hs : ((n + 1) / k - 1).succ = (n + 1) / k := Nat.sub_add_cancel hpos
    rw [hs, he]

private theorem represents_spread (k : ℕ) (hk : k ≠ 0) {f : ℤ⟦X⟧} {c : ℕ → ℤ}
    (hc : Represents f c) : Represents (expand k hk f) (spread k c) := by
  intro N j hj
  rw [ledgerProduct_spread k N hk c, coeff_expand, coeff_expand]
  split_ifs
  · exact hc (N / k) (j / k) (Nat.div_le_div_right hj)
  · rfl

private def ledger (f : ℤ⟦X⟧) (h : constantCoeff f = 1) : ℕ → ℤ :=
  Classical.choose (unique_primitive_euler_ledger f h)

private theorem ledger_spec (f : ℤ⟦X⟧) (h : constantCoeff f = 1) :
    Represents f (ledger f h) :=
  (Classical.choose_spec (unique_primitive_euler_ledger f h)).1

private def ledgerS (k : ℕ) (_hk : k ≠ 0) (_hc : Nat.Coprime k 3) : ℕ → ℤ :=
  ledger (semigroupPolynomial (S k) (6 * k))
    (constantCoeff_semigroupPolynomial _ _)

private def ledgerT : ℕ → ℤ :=
  ledger (semigroupPolynomial T 3)
    (constantCoeff_semigroupPolynomial _ _)

/-- Paper convention: e_j is the exponent of (1-X^j), for j ≥ 1. -/
def exponentS (k : ℕ) (hk : k ≠ 0) (hc : Nat.Coprime k 3) (j : ℕ) : ℤ :=
  -(ledgerS k hk hc (j - 1))

/-- Paper convention: e_j is the exponent of (1-X^j), for j ≥ 1. -/
def exponentT (j : ℕ) : ℤ := -(ledgerT (j - 1))

/-- The model uses the paper's coefficientwise product, with the ledger's sign and offset. -/
theorem exponentS_spec (k : ℕ) (hc : Nat.Coprime k 3) :
    Represents (semigroupPolynomial (S k) (6 * k))
      (fun n => -exponentS k (ne_zero_of_coprime_three hc) hc (n + 1)) := by
  simpa [exponentS, ledgerS] using
    ledger_spec (semigroupPolynomial (S k) (6 * k))
      (constantCoeff_semigroupPolynomial _ _)

/-- Compare the ledgers on the two sides of the cross-multiplied identity. -/
theorem exponent_formula (k : ℕ) (hc : Nat.Coprime k 3) (j : ℕ) (hj : 0 < j) :
    exponentS k (ne_zero_of_coprime_three hc) hc j =
      (if j = 1 then 1 else 0) + (if j = 3 * k then 1 else 0) -
      (if j = 3 then 1 else 0) - (if j = k then 1 else 0) +
      (if k ∣ j then exponentT (j / k) else 0) := by
  have hk := ne_zero_of_coprime_three hc
  let f : ℤ⟦X⟧ := semigroupPolynomial (S k) (6 * k)
  let g : ℤ⟦X⟧ := semigroupPolynomial T 3
  let L := ((1 - X ^ 3) * (1 - X ^ k)) * f
  have hpoly : L = ((1 - X) * (1 - X ^ (3 * k))) * expand k hk g := by
    have h := congrArg (fun p : Polynomial ℤ => (p : ℤ⟦X⟧)) (polynomial_identity k hc)
    simp only [Polynomial.coe_mul, Polynomial.coe_sub, Polynomial.coe_one,
      Polynomial.coe_add, Polynomial.coe_pow, Polynomial.coe_X] at h
    have hg : expand k hk g = (1 - X ^ k + X ^ (3 * k) : ℤ⟦X⟧) := by
      dsimp [g]
      rw [polynomial_T]
      simp only [basePolynomial, Polynomial.coe_add, Polynomial.coe_sub, Polynomial.coe_one,
        Polynomial.coe_X, Polynomial.coe_pow, map_add, map_sub, map_one, map_pow, expand_X]
      rw [← pow_mul, Nat.mul_comm k 3]
    rw [hg]
    exact h
  have hf : constantCoeff f = 1 := constantCoeff_semigroupPolynomial _ _
  have hLc : constantCoeff L = 1 := by
    simp [L, hk, hf]
  have hS : Represents f (ledgerS k hk hc) := ledger_spec _ _
  have hT : Represents g ledgerT := ledger_spec _ _
  have hleft := represents_mul (represents_mul (represents_single 2) (represents_single (k - 1))) hS
  have hright := represents_mul (represents_mul (represents_single 0)
    (represents_single (3 * k - 1))) (represents_spread k hk hT)
  rw [Nat.sub_add_cancel hk.pos] at hleft
  have h3k : 0 < 3 * k := Nat.mul_pos (by decide) hk.pos
  rw [Nat.sub_add_cancel h3k, zero_add, pow_one, ← hpoly] at hright
  have hu := (unique_primitive_euler_ledger L hLc).unique hleft hright
  have atJ := congrFun hu (j - 1)
  have he (m : ℕ) (hm : 0 < m) : j - 1 = m - 1 ↔ j = m := by omega
  have h1 : j - 1 = 0 ↔ j = 1 := by omega
  have hi (P : Prop) [Decidable P] : (if P then (-1 : ℤ) else 0) = -(if P then 1 else 0) := by
    split_ifs <;> simp
  simp only [single, spread, Nat.sub_add_cancel hj, he 3 (by decide), he k hk.pos, h1,
    he (3 * k) h3k, hi] at atJ
  by_cases hd : k ∣ j
  · simp only [ite_eq_left hd] at atJ
    simp only [exponentS, exponentT, ite_eq_left hd]
    omega
  · simp only [ite_eq_right hd] at atJ
    simp only [exponentS, ite_eq_right hd]
    omega

theorem exponent_zero_of_not_dvd (k : ℕ) (hc : Nat.Coprime k 3)
    (j : ℕ) (hj : 3 < j) (hd : ¬ k ∣ j) :
    exponentS k (ne_zero_of_coprime_three hc) hc j = 0 := by
  have hk' : j ≠ k := fun h => hd (h ▸ dvd_refl k)
  have h3k : j ≠ 3 * k := fun h => hd ⟨3, by omega⟩
  rw [exponent_formula k hc j (by omega)]
  simp [hd, hk', h3k, show j ≠ 1 by omega, show j ≠ 3 by omega]

private theorem cubic_root :
    ∃ y : ℝ, y ∈ Set.Icc (-2 : ℝ) (-1) ∧ 1 - y + y ^ 3 = 0 ∧ y < -1 := by
  let f (y : ℝ) := 1 - y + y ^ 3
  have hcont : Continuous f := by unfold f; fun_prop
  have hzero : (0 : ℝ) ∈ Set.Icc (f (-2)) (f (-1)) := by norm_num [f]
  obtain ⟨y, hy, hy0⟩ := intermediate_value_Icc (by norm_num : (-2 : ℝ) ≤ -1)
    hcont.continuousOn hzero
  refine ⟨y, hy, hy0, lt_of_le_of_ne hy.2 ?_⟩
  intro he
  subst y
  norm_num [f] at hy0

/-- Every member of the family has a complex root outside the unit circle. -/
private theorem has_root_outside_unit_circle (k : ℕ) (hk : k ≠ 0) (hc : Nat.Coprime k 3) :
    ∃ z : ℂ, 1 < ‖z‖ ∧ (semigroupPolynomial (S k) (6 * k)).eval₂ (Int.castRingHom ℂ) z = 0 := by
  obtain ⟨y, _, hy0, hy⟩ := cubic_root
  obtain ⟨z, hz⟩ := IsAlgClosed.exists_pow_nat_eq (y : ℂ) hk.pos
  have hyNorm : 1 < ‖(y : ℂ)‖ := by
    rw [Complex.norm_real, Real.norm_eq_abs, abs_of_neg (by linarith)]
    linarith
  have hzNorm : 1 < ‖z‖ := by
    by_contra! h
    have hpow := pow_le_one₀ (norm_nonneg z) h (n := k)
    rw [← norm_pow, hz] at hpow
    exact hpow.not_gt hyNorm
  have hzk3 : z ^ (3 * k) = (y : ℂ) ^ 3 := by
    rw [Nat.mul_comm, pow_mul, hz]
  have hcubic : (1 : ℂ) - (y : ℂ) + (y : ℂ) ^ 3 = 0 := by exact_mod_cast hy0
  have hvanishes := congrArg (Polynomial.eval₂RingHom (Int.castRingHom ℂ) z)
    (polynomial_identity k hc)
  have hx : Polynomial.eval₂RingHom (Int.castRingHom ℂ) z Polynomial.X = z :=
    Polynomial.eval₂_X (Int.castRingHom ℂ) z
  simp only [map_mul, map_sub, map_add, map_one, map_pow, hx] at hvanishes
  rw [hz, hzk3, hcubic, mul_zero] at hvanishes
  have hne (a : ℕ) (ha : a ≠ 0) : 1 - z ^ a ≠ 0 := by
    intro he
    have hz1 := Complex.norm_eq_one_of_pow_eq_one (sub_eq_zero.mp he).symm ha
    exact (ne_of_gt hzNorm) hz1
  have hyNe : 1 - (y : ℂ) ≠ 0 := by simpa only [hz] using hne k hk
  exact ⟨z, hzNorm, (mul_eq_zero.mp hvanishes).resolve_left
    (mul_ne_zero (hne 3 (by decide)) hyNe)⟩

/-- The polynomial cannot be a finite product of cyclotomic polynomials. -/

theorem noncyclotomic (k : ℕ) (hc : Nat.Coprime k 3) :
    ¬ IsCyclotomic (semigroupPolynomial (S k) (6 * k)) := by
  rintro ⟨D, m, _, h⟩
  obtain ⟨z, hz, hzero⟩ := has_root_outside_unit_circle k (ne_zero_of_coprime_three hc) hc
  let eval := Polynomial.eval₂RingHom (Int.castRingHom ℂ) z
  change eval (semigroupPolynomial (S k) (6 * k)) = 0 at hzero
  rw [h, map_prod] at hzero
  obtain ⟨d, _, hd⟩ := Finset.prod_eq_zero_iff.mp hzero
  rw [map_pow] at hd
  have hd0 := eq_zero_of_pow_eq_zero hd
  have hdpos : 0 < d := by
    by_contra! hd'
    have he : d = 0 := by omega
    subst d
    simp [eval] at hd0
  have hroot : (Polynomial.cyclotomic d ℂ).IsRoot z := by
    rw [Polynomial.IsRoot, ← Polynomial.map_cyclotomic_int d ℂ, Polynomial.eval_map]
    exact hd0
  have hone := (Polynomial.isRoot_cyclotomic_iff_charZero hdpos).mp hroot
  exact (ne_of_gt hz) (Complex.norm_eq_one_of_pow_eq_one hone.pow_eq_one hdpos.ne')

/-- Each admissible parameter at least two has late runs of length k - 1. -/
theorem arbitrarily_late_zero_runs (k : ℕ) (hk : 2 ≤ k) (hc : Nat.Coprime k 3)
    (M : ℕ) : ∃ j > M, ∀ i < k - 1, exponentS k (by omega) hc (j + i) = 0 := by
  have hk0 : k ≠ 0 := by omega
  have hle := Nat.le_mul_of_pos_left (m := M + 4) hk0.pos
  refine ⟨k * (M + 4) + 1, by omega, ?_⟩
  intro i hi
  apply exponent_zero_of_not_dvd k hc _ (by omega)
  rw [Nat.dvd_iff_mod_eq_zero]
  have he : k * (M + 4) + 1 + i = (1 + i) + k * (M + 4) := by omega
  rw [he, Nat.add_mul_mod_self_left, Nat.mod_eq_of_lt (by omega)]
  omega

/-- For any prescribed run length, one noncyclotomic semigroup realizes that
length arbitrarily late in its exponent sequence. -/
theorem noncyclotomic_with_arbitrarily_late_zero_runs (L : ℕ) :
    ∃ (k : ℕ) (hc : Nat.Coprime k 3),
      (¬ IsCyclotomic (semigroupPolynomial (S k) (6 * k))) ∧
      ∀ M, ∃ j > M, ∀ i < L, exponentS k (ne_zero_of_coprime_three hc) hc (j + i) = 0 := by
  let k := 1 + 3 * (L + 1)
  have hk : 2 ≤ k := by dsimp [k]; omega
  have hc : Nat.Coprime k 3 :=
    (Nat.coprime_add_mul_left_left 1 3 (L + 1)).mpr (Nat.coprime_one_left 3)
  refine ⟨k, hc, noncyclotomic k hc, ?_⟩
  intro M
  obtain ⟨j, hj, hzero⟩ := arbitrarily_late_zero_runs k hk hc M
  refine ⟨j, hj, fun i hi => hzero i ?_⟩
  dsimp [k]
  omega

private theorem odd_exponent_zero (j : ℕ) (hj : 5 ≤ j) (ho : Odd j) :
    exponentS 2 (by decide) (by decide) j = 0 :=
  exponent_zero_of_not_dvd 2 (by decide) j (by omega) ho.not_two_dvd_nat

/-- The proposed infinite-zero criterion after Question 7.9. -/
def claim : Prop :=
  ∀ (M : AddSubmonoid ℕ) (B : ℕ), (∀ n ≥ B, n ∈ M) →
    ∀ c : ℕ → ℤ, Represents (semigroupPolynomial M B : ℤ⟦X⟧) c →
      Set.Infinite {j : ℕ | 0 < j ∧ c (j - 1) = 0} →
        IsCyclotomic (semigroupPolynomial M B)

/-- The numerical semigroup ⟨3, 8, 10⟩ refutes the infinite-zero criterion. -/
theorem result : ¬ claim := by
  intro h
  let c := fun n => -exponentS 2 (by decide) (by decide) (n + 1)
  apply noncyclotomic 2 (by decide)
  refine h (S 2) 12 (fun n hn => mem_S_of_large (by decide) hn) c
    (exponentS_spec 2 (by decide)) ?_
  apply Set.infinite_of_not_bddAbove
  rintro ⟨B, hB⟩
  apply (not_le_of_gt (show B < 2 * (B + 4) + 1 by omega))
  apply hB
  refine ⟨by omega, ?_⟩
  have hp : 0 < 2 * (B + 4) + 1 := by omega
  have hz := odd_exponent_zero (2 * (B + 4) + 1) (by omega) ⟨B + 4, by ring⟩
  simpa [c, Nat.sub_add_cancel hp] using hz

end D5.S3.Arith.NumericalSemigroups.CiolanInfiniteZeros
