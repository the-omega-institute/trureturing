/- GID: D5/S3/Arith/NumericalSemigroups/FiniteEulerCyclotomic
   generality: G
   mirror-B: D5/B/S3/Arith/NumericalSemigroups/FiniteEulerCyclotomic
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Finite Euler ledgers give cyclotomic products for normalized integral polynomials. -/

import D5.S3.Arith.NumericalSemigroups.NumericalSemigroupPolynomial
import Mathlib.RingTheory.Polynomial.Cyclotomic.Roots
import Mathlib.RingTheory.Polynomial.UniqueFactorization

/-!
# Finite Euler ledgers and cyclotomic factorization

A finite ledger yields a cyclotomic factorization under the polynomial hypotheses below.
-/

noncomputable section

namespace D5.S3.Arith.NumericalSemigroups.FiniteEulerCyclotomic

open Finset PowerSeries UniqueFactorizationMonoid
open D5.S1.Recurrence.Witt.PrimitiveEulerLedger
open NumericalSemigroupPolynomial

private theorem eq_ledgerProduct_of_tail {f : ℤ⟦X⟧} {c : ℕ → ℤ} (hc : Represents f c)
    {N : ℕ} (hN : ∀ i ≥ N, c i = 0) : f = ledgerProduct c N := by
  ext j
  rw [← hc (max N j) j (le_max_right _ _)]
  congr 1
  unfold ledgerProduct
  symm
  refine Finset.prod_subset (range_mono (le_max_left _ _)) fun i _ hi => ?_
  rw [hN i (Nat.le_of_not_gt fun h => hi (mem_range.mpr h)), factor_zero]

private def binomial (i : ℕ) : Polynomial ℤ := 1 - Polynomial.X ^ (i + 1)

private theorem dvd_binomial_product {p : Polynomial ℤ} {c : ℕ → ℤ}
    (hc : Represents (p : ℤ⟦X⟧) c) {N : ℕ} (hN : ∀ i ≥ N, c i = 0) :
    p ∣ ∏ i ∈ range N, binomial i ^ (-c i).toNat := by
  refine ⟨∏ i ∈ range N, binomial i ^ (c i).toNat, ?_⟩
  symm
  apply Polynomial.coe_injective ℤ
  change Polynomial.coeToPowerSeries.ringHom _ = Polynomial.coeToPowerSeries.ringHom _
  simp only [map_mul, map_prod, map_pow, binomial, map_sub, map_one,
    Polynomial.coeToPowerSeries.ringHom_apply, Polynomial.coe_X]
  rw [eq_ledgerProduct_of_tail hc hN, ledgerProduct, ← prod_mul_distrib]
  refine prod_congr rfl fun i _ => ?_
  have hi : i + 1 ≠ 0 := Nat.succ_ne_zero i
  calc
    _ = eulerFactor (i + 1) (c i + -(↑(c i).toNat : ℤ)) := by
      rw [factor_add, factor_neg_nat _ hi]
    _ = eulerFactor (i + 1) (- (↑(-c i).toNat : ℤ)) := by
      congr 1
      omega
    _ = _ := factor_neg_nat _ hi _

private theorem factor_eq_cyclotomic {p : Polynomial ℤ} (hp : p.eval 1 ≠ 0)
    {N : ℕ} {m : ℕ → ℕ} (hd : p ∣ ∏ i ∈ range N, binomial i ^ m i)
    {q : Polynomial ℤ} (hq : q ∈ normalizedFactors p) :
    ∃ d, 1 < d ∧ d ≤ N ∧ q = Polynomial.cyclotomic d ℤ := by
  have hqprime := prime_of_normalized_factor q hq
  obtain ⟨i, hiN, hi⟩ :=
    (hqprime.dvd_finsetProd_iff _).mp ((dvd_of_mem_normalizedFactors hq).trans hd)
  have hbin := hqprime.dvd_of_dvd_pow hi
  have hX : q ∣ (Polynomial.X ^ (i + 1) - 1 : Polynomial ℤ) := by
    rw [← neg_sub]
    exact dvd_neg.mpr hbin
  rw [← Polynomial.prod_cyclotomic_eq_X_pow_sub_one (Nat.succ_pos i)] at hX
  obtain ⟨d, hd, hqd⟩ := (hqprime.dvd_finsetProd_iff _).mp hX
  have hpos := Nat.pos_of_mem_divisors hd
  have hassoc : Associated q (Polynomial.cyclotomic d ℤ) :=
    hqprime.irreducible.associated_of_dvd (Polynomial.cyclotomic.irreducible hpos) hqd
  have he := normalize_eq_normalize_iff.mpr ⟨hassoc.dvd, hassoc.dvd'⟩
  rw [normalize_normalized_factor q hq, (Polynomial.cyclotomic.monic d ℤ).normalize_eq_self] at he
  have hd1 : d ≠ 1 := by
    rintro rfl
    have h := dvd_of_mem_normalizedFactors hq
    rw [he, Polynomial.cyclotomic_one] at h
    obtain ⟨a, ha⟩ := h
    apply hp
    simp [ha, Polynomial.eval_mul]
  have hdN : d ≤ N :=
    (Nat.le_of_dvd (Nat.succ_pos i) (Nat.dvd_of_mem_divisors hd)).trans (mem_range.mp hiN)
  exact ⟨d, by omega, hdN, he⟩

/-- A ledger vanishing from entry `N` gives a cyclotomic factorization at
indices greater than one and at most `N`. Evaluation at one excludes the
factor of index one. The represented constant term fixes the unit. -/
theorem exists_cyclotomic_factorization_of_finite_euler_ledger {p : Polynomial ℤ}
    (hp1 : p.eval 1 ≠ 0)
    {c : ℕ → ℤ} (hc : Represents (p : ℤ⟦X⟧) c)
    {N : ℕ} (hN : ∀ i ≥ N, c i = 0) :
    ∃ (D : Finset ℕ) (m : ℕ → ℕ), (∀ d ∈ D, 1 < d ∧ d ≤ N ∧ 0 < m d) ∧
      p = ∏ d ∈ D, Polynomial.cyclotomic d ℤ ^ m d := by
  classical
  have hp : p.coeff 0 = 1 := by
    simpa [ledgerProduct] using (hc 0 0 (Nat.le_refl 0)).symm
  have hp0 : p ≠ 0 := by rintro rfl; simp at hp
  let factors := normalizedFactors p
  have hfactor (q : Polynomial ℤ) (hq : q ∈ factors) :
      ∃ d, 1 < d ∧ d ≤ N ∧ q = Polynomial.cyclotomic d ℤ :=
    factor_eq_cyclotomic hp1 (dvd_binomial_product hc hN) hq
  let index (q : Polynomial ℤ) : ℕ := if h : q ∈ factors then (hfactor q h).choose else 0
  have hindex (q : Polynomial ℤ) (hq : q ∈ factors) :
      1 < index q ∧ index q ≤ N ∧ q = Polynomial.cyclotomic (index q) ℤ := by
    simpa [index, hq] using (hfactor q hq).choose_spec
  let indices := factors.map index
  have hmap : factors = indices.map (fun d => Polynomial.cyclotomic d ℤ) := by
    rw [show indices = factors.map index from rfl, Multiset.map_map]
    conv_lhs => rw [← Multiset.map_id' factors]
    exact Multiset.map_congr rfl (fun q hq => (hindex q hq).2.2)
  have hbounds (d : ℕ) (hd : d ∈ indices) : 1 < d ∧ d ≤ N := by
    obtain ⟨q, hq, rfl⟩ := Multiset.mem_map.mp hd
    exact ⟨(hindex q hq).1, (hindex q hq).2.1⟩
  have hzero : factors.prod.coeff 0 = 1 := by
    rw [hmap, Polynomial.coeff_zero_multiset_prod, Multiset.map_map]
    apply Multiset.prod_eq_one
    intro a ha
    obtain ⟨d, hd, rfl⟩ := Multiset.mem_map.mp ha
    exact Polynomial.cyclotomic_coeff_zero ℤ (hbounds d hd).1
  obtain ⟨u, hu⟩ := prod_normalizedFactors hp0
  have hu0 : (u : Polynomial ℤ).coeff 0 = 1 := by
    simpa [Polynomial.mul_coeff_zero, show (normalizedFactors p).prod.coeff 0 = 1 from hzero, hp]
      using congrArg (fun q : Polynomial ℤ => q.coeff 0) hu
  have hu1 : (u : Polynomial ℤ) = 1 := by
    obtain ⟨a, _, ha⟩ := Polynomial.isUnit_iff.mp u.isUnit
    rw [← ha] at hu0
    have ha1 : a = 1 := by simpa using hu0
    simpa [ha1] using ha.symm
  refine ⟨indices.toFinset, indices.count, fun d hd => ?_, ?_⟩
  · have hmem := Multiset.mem_toFinset.mp hd
    exact ⟨(hbounds d hmem).1, (hbounds d hmem).2, Multiset.count_pos.mpr hmem⟩
  · rw [hu1, mul_one] at hu
    rw [← hu, show normalizedFactors p = factors from rfl, hmap, Finset.prod_multiset_map_count]

/-- The finite-support implication corresponding to Ciolan et al., Proposition 2.4. -/
theorem isCyclotomic_of_finite_euler_ledger {p : Polynomial ℤ}
    (hp1 : p.eval 1 ≠ 0)
    {c : ℕ → ℤ} (hc : Represents (p : ℤ⟦X⟧) c)
    {N : ℕ} (hN : ∀ i ≥ N, c i = 0) : IsCyclotomic p := by
  obtain ⟨D, m, hbounds, hp⟩ := exists_cyclotomic_factorization_of_finite_euler_ledger hp1 hc hN
  exact ⟨D, m, fun d hd => ⟨Nat.zero_lt_one.trans (hbounds d hd).1, (hbounds d hd).2.2⟩, hp⟩

end D5.S3.Arith.NumericalSemigroups.FiniteEulerCyclotomic
