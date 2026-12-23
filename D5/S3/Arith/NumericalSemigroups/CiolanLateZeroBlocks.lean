/- GID: D5/S3/Arith/NumericalSemigroups/CiolanLateZeroBlocks
   generality: G
   mirror-B: D5/B/S3/Arith/NumericalSemigroups/CiolanLateZeroBlocks
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Arbitrarily late zero blocks of distinct inverse-root length imply cyclotomicity. -/

import D5.S3.Arith.NumericalSemigroups.LateEulerZeroBlocks
import D5.S3.Arith.NumericalSemigroups.FiniteEulerCyclotomic
import D5.S1.Recurrence.Witt.HannaDiagonalGhostPowerIntegrality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Reverse

/-!
# Late zero blocks and cyclotomic numerical semigroups

Arbitrarily late zero blocks of distinct inverse-root length force cyclotomicity.
-/

noncomputable section

namespace D5.S3.Arith.NumericalSemigroups.CiolanLateZeroBlocks

open Finset PowerSeries
open scoped PowerSeries
open D5.S1.Recurrence.Witt.PrimitiveEulerLedger
open D5.S1.Recurrence.Witt.HannaDiagonalGhostPowerIntegrality
open LateEulerZeroBlocks NumericalSemigroupPolynomial FiniteEulerCyclotomic

private theorem reverse_one : (1 : Polynomial ℂ).reverse = 1 := by
  simpa only [map_one] using Polynomial.reverse_C (1 : ℂ)

private theorem reverse_prod {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℂ) :
    (∏ i ∈ s, f i).reverse = ∏ i ∈ s, (f i).reverse := by
  classical
  induction s using Finset.induction_on with
  | empty => simp [reverse_one]
  | insert i s hi ih => simp [hi, Polynomial.reverse_mul_of_domain, ih]

private theorem reverse_pow (p : Polynomial ℂ) (m : ℕ) :
    (p ^ m).reverse = p.reverse ^ m := by
  induction m with
  | zero => simp [reverse_one]
  | succ m ih => simp [pow_succ, Polynomial.reverse_mul_of_domain, ih]

private theorem reverse_linear (u : ℂ) :
    (Polynomial.X - Polynomial.C u).reverse = 1 - Polynomial.C u * Polynomial.X := by
  have hx : (Polynomial.X : Polynomial ℂ).reverse = 1 := by
    simpa only [one_mul, reverse_one] using (Polynomial.reverse_mul_X (1 : Polynomial ℂ))
  rw [sub_eq_add_neg, ← Polynomial.C_neg, Polynomial.reverse_add_C, hx,
    Polynomial.natDegree_X, pow_one]
  simp [sub_eq_add_neg]

/-- The number of distinct complex roots of the reverse polynomial. With
constant coefficient one these are the distinct inverse roots. -/
def distinctInverseRootCount (p : Polynomial ℤ) : ℕ := by
  classical
  exact (p.map (Int.castRingHom ℂ)).reverse.roots.toFinset.card

/-- Factor over the distinct roots of the monic reverse, with the original
polynomial degree retained as the sum of root multiplicities. -/
private theorem exists_inverse_root_factorization (p : Polynomial ℤ) (hp : p.coeff 0 = 1) :
    ∃ (u : Fin (distinctInverseRootCount p) → ℂ) (m : Fin (distinctInverseRootCount p) → ℕ),
      Function.Injective u ∧ (∀ i, 0 < m i) ∧ (∑ i, m i) = p.natDegree ∧
        p.map (Int.castRingHom ℂ) = ∏ i, (1 - Polynomial.C (u i) * Polynomial.X) ^ m i := by
  classical
  let q := p.map (Int.castRingHom ℂ)
  have hq : q.coeff 0 = 1 := by simp [q, hp]
  have hp0 : q.coeff 0 ≠ 0 := by simp [hq]
  have hmap : q.natDegree = p.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℂ) Int.cast_injective p
  have hdeg : q.reverse.natDegree = q.natDegree := by
    simp [Polynomial.reverse_natDegree, Polynomial.natTrailingDegree_eq_zero.mpr (.inr hp0)]
  have hmonic : q.reverse.Monic := by
    rw [Polynomial.Monic, Polynomial.reverse_leadingCoeff,
      Polynomial.trailingCoeff_eq_coeff_zero hp0, hq]
  have hrev : q.reverse.reverse = q := by
    rw [Polynomial.reverse, hdeg, Polynomial.reverse, Polynomial.reflect_reflect]
  let s := q.reverse.roots.toFinset
  let f : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let u (i : Fin s.card) : ℂ := f i
  let m (i : Fin s.card) := q.reverse.roots.count (u i)
  have hprod := (IsAlgClosed.splits q.reverse).eq_prod_roots_of_monic hmonic
  rw [Finset.prod_multiset_map_count] at hprod
  refine ⟨u, m, Subtype.val_injective.comp f.injective, ?_, ?_, ?_⟩
  · intro i
    apply Multiset.count_pos.mpr
    exact Multiset.mem_toFinset.mp (f i).property
  · calc
      _ = ∑ a ∈ s, q.reverse.roots.count a := by
        rw [← Finset.sum_coe_sort s]
        exact Fintype.sum_equiv f _ _ (fun _ => rfl)
      _ = q.reverse.roots.card := Multiset.toFinset_sum_count_eq _
      _ = p.natDegree :=
        (IsAlgClosed.splits q.reverse).natDegree_eq_card_roots.symm.trans (hdeg.trans hmap)
  · calc
      q = (∏ a ∈ s, (Polynomial.X - Polynomial.C a) ^ q.reverse.roots.count a).reverse :=
        hrev.symm.trans (congrArg Polynomial.reverse hprod)
      _ = ∏ a ∈ s, (1 - Polynomial.C a * Polynomial.X) ^ q.reverse.roots.count a := by
        rw [reverse_prod]
        simp only [reverse_pow, reverse_linear]
      _ = _ := by
        rw [← Finset.prod_coe_sort s]
        exact (Fintype.prod_equiv f _ _ (fun _ => rfl)).symm

open PowerSeries

private def linearFactor (u : ℂ) : ℂ⟦X⟧ := 1 - C u * X

private def rootGhost (u : ℂ) : ℂ⟦X⟧ := PowerSeries.mk (fun n => if n = 0 then 0 else u ^ n)

private theorem geom_mul_linearFactor (u : ℂ) :
    PowerSeries.mk (fun n => u ^ n) * linearFactor u = 1 := by
  rw [linearFactor, mul_sub, mul_one]
  rw [show PowerSeries.mk (fun n => u ^ n) * (C u * X) =
      C u * (PowerSeries.mk (fun n => u ^ n) * X) by ring]
  ext n
  cases n with
  | zero => simp [coeff_one]
  | succ n =>
      simp [coeff_mk, coeff_one, coeff_C_mul, coeff_succ_mul_X, pow_succ']

private theorem rootGhost_mul_linearFactor (u : ℂ) :
    rootGhost u * linearFactor u = C u * X := by
  have hshift : rootGhost u = (C u * X) * PowerSeries.mk (fun n => u ^ n) := by
    rw [mul_assoc]
    ext n
    cases n with
    | zero => simp [rootGhost, coeff_mk, coeff_C_mul]
    | succ n => simp [rootGhost, coeff_mk, coeff_C_mul, coeff_succ_X_mul, pow_succ']
  rw [hshift, mul_assoc, geom_mul_linearFactor, mul_one]

private theorem derivative_linearFactor (u : ℂ) :
    derivative (linearFactor u) = -C u := by
  simp [linearFactor, map_sub, Derivation.leibniz, smul_eq_mul]

private theorem derivative_linearFactor_pow (u : ℂ) (m : ℕ) :
    -(X * derivative (linearFactor u ^ m)) = (m : ℂ⟦X⟧) * rootGhost u *
      linearFactor u ^ m := by
  cases m with
  | zero => simp
  | succ m =>
      rw [derivative_pow, derivative_linearFactor, Nat.add_one_sub_one]
      calc
        _ = (↑(m + 1) * linearFactor u ^ m) * (C u * X) := by ring
        _ = _ := by rw [← rootGhost_mul_linearFactor u, pow_succ]; ring

private theorem derivative_prod_factors {ι : Type*} (s : Finset ι)
    (u : ι → ℂ) (m : ι → ℕ) :
    -(X * derivative (∏ i ∈ s, linearFactor (u i) ^ m i)) =
      (∑ i ∈ s, (m i : ℂ⟦X⟧) * rootGhost (u i)) * ∏ i ∈ s, linearFactor (u i) ^ m i := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | insert i s hi ih =>
      rw [prod_insert hi, sum_insert hi, Derivation.leibniz, smul_eq_mul, smul_eq_mul]
      rw [show -(X * (linearFactor (u i) ^ m i * derivative (∏ j ∈ s, linearFactor (u j) ^ m j) +
           (∏ j ∈ s, linearFactor (u j) ^ m j) * derivative (linearFactor (u i) ^ m i))) =
          linearFactor (u i) ^ m i * (-(X * derivative (∏ j ∈ s, linearFactor (u j) ^ m j))) +
          (∏ j ∈ s, linearFactor (u j) ^ m j) *
            (-(X * derivative (linearFactor (u i) ^ m i))) by ring]
      rw [ih, derivative_linearFactor_pow]
      ring

/-- The negative formal logarithmic derivative gives the power sums of the inverse roots. -/
private theorem derivative_polynomial_factors {r : ℕ} (u : Fin r → ℂ) (m : Fin r → ℕ)
    {p : Polynomial ℂ} (hp : p = ∏ i, (1 - Polynomial.C (u i) * Polynomial.X) ^ m i) :
    -(X * derivative (p : ℂ⟦X⟧)) =
      PowerSeries.mk (fun n => if n = 0 then 0 else moments u m n) * (p : ℂ⟦X⟧) := by
  have hcoe : (p : ℂ⟦X⟧) = ∏ i, linearFactor (u i) ^ m i := by
    rw [hp]
    change Polynomial.coeToPowerSeries.ringHom _ = _
    simp [linearFactor]
  rw [hcoe, derivative_prod_factors]
  congr 1
  ext n
  cases n with
  | zero => simp [rootGhost, coeff_mk]
  | succ n => simp [rootGhost, moments, coeff_mk]

/-- The ledger uses degree `n+1` and the opposite sign from the paper. -/
def eulerExponent (c : ℕ → ℤ) (n : ℕ) : ℤ := -c (n - 1)

/-- The ghost form of Ciolan et al., Lemma 3.5, equation (16), for an
integral polynomial and its represented Euler product. -/
private theorem moments_eq_euler_ghost {r : ℕ} (u : Fin r → ℂ) (m : Fin r → ℕ)
    (p : Polynomial ℤ) (c : ℕ → ℤ)
    (hc : Represents (p : ℤ⟦X⟧) c)
    (hfactor : p.map (Int.castRingHom ℂ) =
      ∏ i, (1 - Polynomial.C (u i) * Polynomial.X) ^ m i)
    (n : ℕ) (hn : 0 < n) :
    moments u m n = ∑ j ∈ n.divisors, (j : ℂ) * (eulerExponent c j : ℂ) := by
  let f : ℂ⟦X⟧ := (p.map (Int.castRingHom ℂ) : Polynomial ℂ)
  let a (n : ℕ) : ℂ := divisorGhost (fun d => c (d - 1)) n
  have hseries : eulerSeries c = (p : ℤ⟦X⟧) := by
    ext k
    exact (euler_series_represents c k k le_rfl).symm.trans (hc k k le_rfl)
  have hexp : f = exponentialSum a := by
    have h := euler_series_exponential c a (fun _ _ => rfl)
    rw [hseries] at h
    simpa [f] using h
  have hEuler : X * derivative f = (PowerSeries.mk (fun j => if j = 0 then 0 else a j)) * f := by
    have hd := exponential_sum_equation a
    rw [← hexp] at hd
    change X * derivative f = (PowerSeries.mk (fun j => if j = 0 then 0 else a j -
      coeff j ((X * derivative (0 : ℂ⟦X⟧)) * 0 *
        invOfUnit (1 - C (j : ℂ) * 0) 1))) * f at hd
    simpa only [mul_zero, zero_mul, map_zero, sub_zero] using hd
  have hroot := derivative_polynomial_factors u m hfactor
  change -(X * derivative f) = _ at hroot
  have hp : p.coeff 0 = 1 := by
    simpa [ledgerProduct] using (hc 0 0 (Nat.le_refl 0)).symm
  have hunit : IsUnit f := by
    apply isUnit_iff_constantCoeff.mpr
    change IsUnit ((p.map (Int.castRingHom ℂ)).coeff 0)
    rw [Polynomial.coeff_map, hp, map_one]
    exact isUnit_one
  have heq : PowerSeries.mk (fun j => if j = 0 then 0 else moments u m j) =
      -(PowerSeries.mk (fun j => if j = 0 then 0 else a j)) := by
    apply hunit.mul_right_cancel
    rw [← hroot, hEuler, neg_mul]
  have h := congrArg (coeff n) heq
  simp only [coeff_mk, hn.ne', ite_false, map_neg] at h
  simpa [a, divisorGhost, eulerExponent, mul_neg, sum_neg_distrib] using h

/-- The distinct roots of the reverse are no more numerous than the original degree. -/
theorem distinctInverseRootCount_le_natDegree (p : Polynomial ℤ) :
    distinctInverseRootCount p ≤ p.natDegree := by
  classical
  let q := p.map (Int.castRingHom ℂ)
  calc
    distinctInverseRootCount p ≤ q.reverse.roots.card := Multiset.toFinset_card_le _
    _ ≤ q.reverse.natDegree := Polynomial.card_roots' _
    _ ≤ q.natDegree := Polynomial.reverse_natDegree_le _
    _ ≤ p.natDegree := Polynomial.natDegree_map_le

private theorem lateZeroBlocks_of_le {e : ℕ → ℤ} {r d : ℕ}
    (hr : r ≤ d) (hz : LateZeroBlocks e d) : LateZeroBlocks e r := by
  intro B
  obtain ⟨N, hN, hzero⟩ := hz B
  exact ⟨N, hN, fun j hj => hzero j (hj.trans_le hr)⟩

/-- A window of distinct inverse-root length gives the divisor-count test for
the Euler exponents. The degree still counts all root multiplicities. -/
theorem polynomial_exponent_eq_zero_of_distinct_inverse_root_blocks (p : Polynomial ℤ)
    (c : ℕ → ℤ) (hc : Represents (p : ℤ⟦X⟧) c)
    (hz : LateZeroBlocks (eulerExponent c) (distinctInverseRootCount p)) {n : ℕ}
    (hn : n.divisors.card * p.natDegree < n) : eulerExponent c n = 0 := by
  have hp : p.coeff 0 = 1 := by
    simpa [ledgerProduct] using (hc 0 0 (Nat.le_refl 0)).symm
  obtain ⟨u, m, hu, hm, hsum, hfactor⟩ := exists_inverse_root_factorization p hp
  exact exponent_eq_zero_of_late_zero_blocks_of_divisor_count u m hu hm
    (moments_eq_euler_ghost u m p c hc hfactor) hz (hsum.symm ▸ hn)

/-- Arbitrarily late degree-length blocks force the Euler exponents to vanish
above four times the square of the degree. -/
theorem polynomial_exponent_eq_zero_of_late_zero_blocks (p : Polynomial ℤ)
    (c : ℕ → ℤ) (hc : Represents (p : ℤ⟦X⟧) c)
    (hz : LateZeroBlocks (eulerExponent c) p.natDegree) {n : ℕ}
    (hn : 4 * p.natDegree ^ 2 < n) : eulerExponent c n = 0 := by
  exact polynomial_exponent_eq_zero_of_distinct_inverse_root_blocks p c hc
    (lateZeroBlocks_of_le (distinctInverseRootCount_le_natDegree p) hz)
    (card_divisors_mul_lt_of_four_mul_sq_lt hn)

/-- For a represented polynomial, arbitrarily late degree-length zero blocks
are equivalent to a zero tail in the ledger. -/
theorem lateZeroBlocks_natDegree_iff_finite_euler_ledger (p : Polynomial ℤ) (c : ℕ → ℤ)
    (hc : Represents (p : ℤ⟦X⟧) c) :
    LateZeroBlocks (eulerExponent c) p.natDegree ↔ ∃ N : ℕ, ∀ i ≥ N, c i = 0 := by
  constructor
  · intro hz
    use 4 * p.natDegree ^ 2
    intro i hi
    have h := polynomial_exponent_eq_zero_of_late_zero_blocks p c hc hz (n := i + 1) (by omega)
    simpa [eulerExponent] using h
  · rintro ⟨N, hN⟩ B
    refine ⟨max 1 B + N, by omega, fun j _ => ?_⟩
    have h := hN (max 1 B + N + j - 1) (by have := le_max_left 1 B; omega)
    simp [eulerExponent, h]

/-- Arbitrarily late blocks of distinct inverse-root length force an actual
cyclotomic factorization of the finite-gap polynomial. -/
theorem cyclotomic_of_distinct_inverse_root_blocks (S : AddSubmonoid ℕ) (B : ℕ)
    (c : ℕ → ℤ)
    (hc : Represents (semigroupPolynomial S B : ℤ⟦X⟧) c)
    (hz : LateZeroBlocks (eulerExponent c) (distinctInverseRootCount (semigroupPolynomial S B))) :
    IsCyclotomic (semigroupPolynomial S B) := by
  let p := semigroupPolynomial S B
  refine isCyclotomic_of_finite_euler_ledger ?_ hc (N := 4 * p.natDegree ^ 2) ?_
  · simp [eval_one_semigroupPolynomial]
  · intro i hi
    have h := polynomial_exponent_eq_zero_of_distinct_inverse_root_blocks p c hc hz
      (n := i + 1) (card_divisors_mul_lt_of_four_mul_sq_lt (by omega))
    simpa [eulerExponent] using h

/-- The original degree-length criterion as a specialization of the
distinct inverse-root criterion. -/
theorem cyclotomic_of_late_zero_blocks (S : AddSubmonoid ℕ) (B : ℕ)
    (c : ℕ → ℤ)
    (hc : Represents (semigroupPolynomial S B : ℤ⟦X⟧) c)
    (hz : LateZeroBlocks (eulerExponent c) (semigroupPolynomial S B).natDegree) :
    IsCyclotomic (semigroupPolynomial S B) := by
  exact cyclotomic_of_distinct_inverse_root_blocks S B c hc
    (lateZeroBlocks_of_le (distinctInverseRootCount_le_natDegree _) hz)

end D5.S3.Arith.NumericalSemigroups.CiolanLateZeroBlocks
