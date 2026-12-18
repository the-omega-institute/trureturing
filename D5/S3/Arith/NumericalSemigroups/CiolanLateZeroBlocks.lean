/- GID: D5/S3/Arith/NumericalSemigroups/CiolanLateZeroBlocks
   generality: G
   mirror-B: D5/B/S3/Arith/NumericalSemigroups/CiolanLateZeroBlocks
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Arbitrarily late degree-length zero blocks imply cyclotomic factorization for numerical semigroups. -/

import D5.S3.Arith.NumericalSemigroups.LateEulerZeroBlocks
import D5.S3.Arith.NumericalSemigroups.FiniteEulerCyclotomic
import D5.S1.Recurrence.Witt.HannaDiagonalGhostPowerIntegrality
import Mathlib.Analysis.Complex.Polynomial.Basic
import Mathlib.Algebra.Polynomial.Reverse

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

/-- Factor over the distinct roots of the monic reverse, with the original
polynomial degree retained as the sum of root multiplicities. -/
private theorem exists_inverse_root_factorization (p : Polynomial ℂ) (hp : p.coeff 0 = 1) :
    ∃ (r : ℕ) (u : Fin r → ℂ) (m : Fin r → ℕ),
      Function.Injective u ∧ (∀ i, 0 < m i) ∧ (∑ i, m i) = p.natDegree ∧
        p = ∏ i, (1 - Polynomial.C (u i) * Polynomial.X) ^ m i := by
  classical
  have hp0 : p.coeff 0 ≠ 0 := by simp [hp]
  have hdeg : p.reverse.natDegree = p.natDegree := by
    simp [Polynomial.reverse_natDegree, Polynomial.natTrailingDegree_eq_zero.mpr (.inr hp0)]
  have hmonic : p.reverse.Monic := by
    rw [Polynomial.Monic, Polynomial.reverse_leadingCoeff,
      Polynomial.trailingCoeff_eq_coeff_zero hp0, hp]
  have hrev : p.reverse.reverse = p := by
    rw [Polynomial.reverse, hdeg, Polynomial.reverse, Polynomial.reflect_reflect]
  let s := p.reverse.roots.toFinset
  let f : Fin s.card ≃ s := (Fintype.equivFinOfCardEq (Fintype.card_coe s)).symm
  let u (i : Fin s.card) : ℂ := f i
  let m (i : Fin s.card) := p.reverse.roots.count (u i)
  have hprod := (IsAlgClosed.splits p.reverse).eq_prod_roots_of_monic hmonic
  rw [Finset.prod_multiset_map_count] at hprod
  refine ⟨s.card, u, m, Subtype.val_injective.comp f.injective, ?_, ?_, ?_⟩
  · intro i
    apply Multiset.count_pos.mpr
    exact Multiset.mem_toFinset.mp (f i).property
  · calc
      _ = ∑ a ∈ s, p.reverse.roots.count a := by
        rw [← Finset.sum_coe_sort s]
        exact Fintype.sum_equiv f _ _ (fun _ => rfl)
      _ = p.reverse.roots.card := Multiset.toFinset_sum_count_eq _
      _ = p.natDegree := (IsAlgClosed.splits p.reverse).natDegree_eq_card_roots.symm.trans hdeg
  · calc
      p = (∏ a ∈ s, (Polynomial.X - Polynomial.C a) ^ p.reverse.roots.count a).reverse :=
        hrev.symm.trans (congrArg Polynomial.reverse hprod)
      _ = ∏ a ∈ s, (1 - Polynomial.C a * Polynomial.X) ^ p.reverse.roots.count a := by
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
          (∏ j ∈ s, linearFactor (u j) ^ m j) * (-(X * derivative (linearFactor (u i) ^ m i))) by ring]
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

/-- The power sums for any inverse-root factorization agree with the ghost
coefficients of the unique integer Euler product. -/
private theorem moments_eq_euler_ghost {r : ℕ} (u : Fin r → ℂ) (m : Fin r → ℕ)
    (p : Polynomial ℤ) (hp : p.coeff 0 = 1) (c : ℕ → ℤ)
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

/-- For an integral polynomial with a represented Euler ledger, arbitrarily late
blocks of degree length force its Euler exponents to vanish above four times
the square of the degree. -/
theorem polynomial_exponent_eq_zero_of_late_zero_blocks (p : Polynomial ℤ)
    (c : ℕ → ℤ) (hc : Represents (p : ℤ⟦X⟧) c)
    (hz : LateZeroBlocks (eulerExponent c) p.natDegree) {n : ℕ}
    (hn : 4 * p.natDegree ^ 2 < n) : eulerExponent c n = 0 := by
  have hp : p.coeff 0 = 1 := by
    simpa [ledgerProduct] using (hc 0 0 (Nat.le_refl 0)).symm
  let q := p.map (Int.castRingHom ℂ)
  have hq : q.coeff 0 = 1 := by simp [q, hp]
  have hdeg : q.natDegree = p.natDegree :=
    Polynomial.natDegree_map_eq_of_injective (f := Int.castRingHom ℂ) Int.cast_injective p
  obtain ⟨r, u, m, hu, hm, hsum, hfactor⟩ := exists_inverse_root_factorization q hq
  rw [hdeg] at hsum
  have hr : r ≤ p.natDegree := by
    rw [← hsum]
    simpa using (sum_le_sum (s := (univ : Finset (Fin r))) fun i _ => hm i :
      ∑ _i : Fin r, 1 ≤ ∑ i, m i)
  have hzModes : LateZeroBlocks (eulerExponent c) r := by
    intro B
    obtain ⟨N, hN, hzero⟩ := hz B
    exact ⟨N, hN, fun j hj => hzero j (hj.trans_le hr)⟩
  exact exponent_eq_zero_of_late_zero_blocks u m hu hm
    (moments_eq_euler_ghost u m p hp c hc hfactor)
    hzModes (hsum.symm ▸ hn)

/-- Arbitrarily late blocks of degree length force an actual cyclotomic
factorization of the finite-gap polynomial. -/
theorem cyclotomic_of_late_zero_blocks (S : AddSubmonoid ℕ) (B : ℕ)
    (c : ℕ → ℤ)
    (hc : Represents (semigroupPolynomial S B : ℤ⟦X⟧) c)
    (hz : LateZeroBlocks (eulerExponent c) (semigroupPolynomial S B).natDegree) :
    IsCyclotomic (semigroupPolynomial S B) := by
  let p := semigroupPolynomial S B
  refine isCyclotomic_of_finite_euler_ledger ?_ hc
    (N := 4 * p.natDegree ^ 2) ?_
  · simp [eval_one_semigroupPolynomial]
  · intro i hi
    have h := polynomial_exponent_eq_zero_of_late_zero_blocks p c hc hz
      (n := i + 1) (by omega)
    simpa [eulerExponent] using h

end D5.S3.Arith.NumericalSemigroups.CiolanLateZeroBlocks
