/- GID: D5/S3/Arith/Recurrence/PlasticPisotPeriod
   generality: G
   mirror-B: D5/B/S3/Arith/Recurrence/PlasticPisotPeriod
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.FieldTheory.Finite.Basic]
   utility: none
   digest: Real greedy return at the plastic cubic forces a quadratic finite-field order divisor. -/

import Mathlib.Tactic.Ring
import Mathlib.GroupTheory.OrderOfElement
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Algebra.CharP.Frobenius
import Mathlib.Algebra.Polynomial.SpecificDegree
import Mathlib.RingTheory.Polynomial.RationalRoot
import Mathlib.FieldTheory.Minpoly.Field
import Mathlib.Data.Int.Order.Units
import Mathlib.Tactic.NormNum
import Mathlib.Algebra.Order.Archimedean.Real.Basic
import Mathlib.RingTheory.Polynomial.Resultant.Basic
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.NumberTheory.LegendreSymbol.QuadraticReciprocity
import Mathlib.Data.Nat.Prime.Factorial
import Mathlib.Data.Nat.Factors
import Mathlib.Algebra.QuadraticAlgebra.Discriminant
import Mathlib.Algebra.CharP.Algebra
import Mathlib.Topology.Order.IntermediateValue
import Mathlib.Tactic.FunProp
import Mathlib.Analysis.Complex.Basic
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum.Prime

set_option autoImplicit false

open Polynomial

namespace D5.S3.Arith.Recurrence.PlasticPisotPeriod

/-- The actual plastic-number minimal-polynomial candidate. -/
noncomputable def plastic : ℤ[X] := X ^ 3 - X - 1

/-- Polynomial representative of the literal integer-digit remainder recurrence
    starting at the plastic number minus one, with base its n-th power. -/
noncomputable def remainder (n : ℕ) (digit : ℕ → ℤ) : ℕ → ℤ[X]
  | 0 => X - 1
  | s + 1 => X ^ n * remainder n digit s - C (digit s)

def evalAt {K : Type*} [Field K] (x : K) : ℤ[X] →+* K :=
  eval₂RingHom (Int.castRingHom K) x

@[simp] theorem evalAt_X {K : Type*} [Field K] (x : K) :
    evalAt x X = x := by simp [evalAt]

@[simp] theorem evalAt_C {K : Type*} [Field K] (x : K) (z : ℤ) :
    evalAt x (C z) = (z : K) := by simp [evalAt]

/-- Distinct roots of the literal cubic determine its third root and product. -/
theorem plastic_third_product {K : Type*} [Field K] {b c : K}
    (hb : b ^ 3 = b + 1) (hc : c ^ 3 = c + 1) (hne : b ≠ c) :
    (-(b + c)) * b * c = 1 := by
  have hmul : (b - c) * (b ^ 2 + b * c + c ^ 2 - 1) = 0 := by
    calc
      _ = (b ^ 3 - b - 1) - (c ^ 3 - c - 1) := by ring
      _ = 0 := by rw [hb, hc]; ring
  have hs : b ^ 2 + b * c + c ^ 2 = 1 :=
    sub_eq_zero.mp ((mul_eq_zero.mp hmul).resolve_left (sub_ne_zero.mpr hne))
  calc
    _ = b ^ 3 - b * (b ^ 2 + b * c + c ^ 2) := by ring
    _ = 1 := by rw [hb, hs]; ring

/-- Actual integer digit terms cancel under two reductions with coincident bases. -/
theorem remainder_difference {K : Type*} [Field K] {b c : K} {n : ℕ}
    (h : b ^ n = c ^ n) (digit : ℕ → ℤ) (s : ℕ) :
    evalAt b (remainder n digit s) - evalAt c (remainder n digit s) =
      (b ^ n) ^ s * (b - c) := by
  induction s with
  | zero =>
    simp [remainder, evalAt]
  | succ s ih =>
    simp only [remainder, map_sub, map_mul, map_pow, evalAt_X, evalAt_C]
    rw [← h]
    calc
      _ = b ^ n * (evalAt b (remainder n digit s) -
             evalAt c (remainder n digit s)) := by ring
      _ = _ := by rw [ih, pow_succ]; ring

/-- A polynomial multiple of the literal cubic vanishes at a cubic root. -/
theorem evalAt_plastic {K : Type*} [Field K] {b : K}
    (hb : b ^ 3 = b + 1) : evalAt b plastic = 0 := by
  simp only [plastic, map_sub, map_pow, evalAt_X, map_one]
  rw [hb]
  ring

/-- A return of the actual polynomial remainder modulo the plastic cubic forces
    a period multiple of the order of the collided base. -/
theorem collision_period {K : Type*} [Field K] {b c : K}
    (hb : b ^ 3 = b + 1) (hc : c ^ 3 = c + 1) (hne : b ≠ c)
    {n s t : ℕ} (hbase : b ^ n = c ^ n) (hunit : b ^ n ≠ 0)
    (digit : ℕ → ℤ)
    (hreturn : plastic ∣ remainder n digit (s + t) - remainder n digit s) :
    orderOf (b ^ n) ∣ t := by
  obtain ⟨Q, hQ⟩ := hreturn
  have hbeq : evalAt b (remainder n digit (s + t)) =
      evalAt b (remainder n digit s) := by
    have h := congrArg (evalAt b) hQ
    simpa only [map_sub, map_mul, evalAt_plastic hb, zero_mul, sub_eq_zero] using h
  have hceq : evalAt c (remainder n digit (s + t)) =
      evalAt c (remainder n digit s) := by
    have h := congrArg (evalAt c) hQ
    simpa only [map_sub, map_mul, evalAt_plastic hc, zero_mul, sub_eq_zero] using h
  have hdiff : (b ^ n) ^ (s + t) * (b - c) =
      (b ^ n) ^ s * (b - c) := by
    rw [← remainder_difference hbase digit (s+t),
        ← remainder_difference hbase digit s, hbeq, hceq]
  have hpow := mul_right_cancel₀ (sub_ne_zero.mpr hne) hdiff
  rw [pow_add] at hpow
  have hpow' : (b ^ n) ^ s * (b ^ n) ^ t = (b ^ n) ^ s * 1 := by simpa using hpow
  exact orderOf_dvd_iff_pow_eq_one.mpr (mul_left_cancel₀ (pow_ne_zero _ hunit) hpow')

/-- In the transposition Frobenius factorization of the actual cubic, the period
    is a multiple of the order of the fixed third root - the population used in
    Akiyama--Hichri Conjecture 1's refutation. -/
theorem frobenius_period {K : Type*} [Field K] {b c : K}
    (hb : b ^ 3 = b + 1) (hc : c ^ 3 = c + 1) (hne : b ≠ c)
    {p s t : ℕ} (hbc : b ^ p = c) (hcb : c ^ p = b)
    (digit : ℕ → ℤ)
    (hreturn : plastic ∣ remainder (p+1) digit (s+t) - remainder (p+1) digit s) :
    orderOf (-(b+c)) ∣ t := by
  have hprod := plastic_third_product hb hc hne
  have hbase : b ^ (p+1) = c ^ (p+1) := by
    rw [pow_succ, pow_succ, hbc, hcb]
    ring
  have hprod' : (-(b+c)) * b ^ (p+1) = 1 := by
    rw [pow_succ, hbc]
    calc
      _ = (-(b+c))*b*c := by ring
      _ = 1 := hprod
  have hunit : b ^ (p+1) ≠ 0 := by
    intro hz
    rw [hz, mul_zero] at hprod'
    exact zero_ne_one hprod'
  have ht := orderOf_dvd_iff_pow_eq_one.mp
    (collision_period hb hc hne hbase hunit digit hreturn)
  apply orderOf_dvd_iff_pow_eq_one.mpr
  have h := congrArg (fun x : K => x ^ t) hprod'
  rwa [mul_pow, ht, mul_one, one_pow] at h

/-- The same theorem for the actual quadratic finite-field Frobenius, without
    assuming separately that the second root lies on the cubic or returns. -/
theorem quadratic_frobenius_period {K : Type*} [Field K] [Fintype K]
    {p : ℕ} [ExpChar K p] (hcard : Fintype.card K = p ^ 2) {b : K}
    (hb : b ^ 3 = b + 1) (hne : b ≠ b ^ p)
    {s t : ℕ} (digit : ℕ → ℤ)
    (hreturn : plastic ∣ remainder (p+1) digit (s+t) - remainder (p+1) digit s) :
    orderOf (-(b + b ^ p)) ∣ t := by
  have hc : (b ^ p) ^ 3 = b ^ p + 1 := by
    have h := congrArg (frobenius K p) hb
    simpa only [map_pow, map_add, map_one, frobenius_def] using h
  have hcb : (b ^ p) ^ p = b := by
    rw [← pow_mul, ← pow_two, ← hcard]
    exact FiniteField.pow_card b
  exact frobenius_period hb hc hne rfl hcb digit hreturn

theorem plastic_monic : plastic.Monic := by
  unfold plastic
  apply Monic.sub_of_left
  · apply Monic.sub_of_left
    · exact monic_X_pow 3
    · simp
  · rw [degree_sub_eq_left_of_degree_lt (by simp : (X : ℤ[X]).degree < (X ^ 3 : ℤ[X]).degree)]
    simp

theorem plastic_rat_natDegree : (plastic.map (Int.castRingHom ℚ)).natDegree = 3 := by
  simp only [plastic, Polynomial.map_sub, Polynomial.map_pow, Polynomial.map_X, Polynomial.map_one]
  rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_sub_eq_left_of_natDegree_lt]
  · simp
  · simp
  · rw [natDegree_sub_eq_left_of_natDegree_lt (by simp : (X : ℚ[X]).natDegree < (X ^ 3 : ℚ[X]).natDegree)]
    simp

theorem plastic_rat_irreducible : Irreducible (plastic.map (Int.castRingHom ℚ)) := by
  apply irreducible_of_degree_le_three_of_not_isRoot
  · rw [plastic_rat_natDegree]
    decide
  · intro x hx
    have hroot : aeval x plastic = 0 := by
      simpa [Polynomial.IsRoot, plastic, Polynomial.aeval_def] using hx
    obtain ⟨z, hz, hd⟩ := exists_integer_of_is_root_of_monic plastic_monic hroot
    have hd' : z ∣ (-1 : ℤ) := by
      simpa [plastic, coeff_sub, coeff_X_pow] using hd
    have hu : IsUnit z := isUnit_of_dvd_one (by simpa using hd')
    have hzabs : |z| = 1 := Int.isUnit_iff_abs_eq.mp hu
    have hz' : z = 1 ∨ z = -1 := by
      by_cases h : 0 ≤ z
      · rw [abs_of_nonneg h] at hzabs
        exact Or.inl hzabs
      · rw [abs_of_neg (lt_of_not_ge h)] at hzabs
        exact Or.inr (by omega)
    rcases hz' with h | h
    · rw [h] at hz
      rw [hz] at hroot
      norm_num [plastic] at hroot
    · rw [h] at hz
      rw [hz] at hroot
      norm_num [plastic] at hroot

/-- Every integer polynomial vanishing at a characteristic-zero plastic root is
    divisible by the literal cubic over the integers. -/
theorem plastic_dvd_of_eval_zero {K : Type*} [Field K] [Algebra ℚ K]
    {b : K} (hb : b ^ 3 = b + 1) {q : ℤ[X]} (hq : evalAt b q = 0) :
    plastic ∣ q := by
  have heval (r : ℤ[X]) : aeval b (r.map (Int.castRingHom ℚ)) = evalAt b r := by
    change aeval b (r.map (algebraMap ℤ ℚ)) = evalAt b r
    rw [Polynomial.aeval_map_algebraMap]
    rfl
  apply (Polynomial.map_dvd_map (Int.castRingHom ℚ) Int.cast_injective plastic_monic).mp
  have hp : aeval b (plastic.map (Int.castRingHom ℚ)) = 0 := by
    rw [heval]
    exact evalAt_plastic hb
  apply (plastic_rat_irreducible.dvd_iff_aeval_eq_zero hp).mp
  rwa [heval]

/-- The actual greedy real remainder process with integer floor digits. -/
noncomputable def greedyRemainder (B y : ℝ) : ℕ → ℝ
  | 0 => y
  | s+1 => B * greedyRemainder B y s - (⌊B * greedyRemainder B y s⌋ : ℤ)

noncomputable def greedyDigit (B y : ℝ) (s : ℕ) : ℤ :=
  ⌊B * greedyRemainder B y s⌋

/-- Evaluation of the literal polynomial remainder gives the genuine greedy
    real remainder at every index. -/
theorem eval_greedyRemainder (β : ℝ) (n s : ℕ) :
    evalAt β (remainder n (greedyDigit (β ^ n) (β-1)) s) =
      greedyRemainder (β ^ n) (β-1) s := by
  induction s with
  | zero => simp [remainder, greedyRemainder]
  | succ s ih =>
    simp only [remainder, map_sub, map_mul, map_pow, evalAt_X, evalAt_C]
    rw [ih]
    rfl

/-- A genuine real greedy-remainder return at the plastic root, not a stipulated
    polynomial return, forces the quadratic finite-field order divisor. -/
theorem real_greedy_return_period {β : ℝ} (hβ : β ^ 3 = β + 1)
    {K : Type*} [Field K] [Fintype K] {p : ℕ} [ExpChar K p]
    (hcard : Fintype.card K = p ^ 2) {b : K}
    (hb : b ^ 3 = b + 1) (hne : b ≠ b ^ p) {s t : ℕ}
    (hreturn : greedyRemainder (β ^ (p+1)) (β-1) (s+t) =
      greedyRemainder (β ^ (p+1)) (β-1) s) :
    orderOf (-(b + b ^ p)) ∣ t := by
  apply quadratic_frobenius_period hcard hb hne (greedyDigit (β ^ (p+1)) (β-1))
  apply plastic_dvd_of_eval_zero hβ
  rw [map_sub, eval_greedyRemainder, eval_greedyRemainder, hreturn, sub_self]

open scoped BigOperators

noncomputable def periodObstruction (t : ℕ) : ℤ :=
  plastic.resultant (X ^ t - 1) 3 t

theorem plastic_natDegree : plastic.natDegree = 3 := by
  unfold plastic
  rw [natDegree_sub_eq_left_of_natDegree_lt, natDegree_sub_eq_left_of_natDegree_lt]
  · simp
  · simp
  · rw [natDegree_sub_eq_left_of_natDegree_lt (by simp : (X : ℤ[X]).natDegree < (X ^ 3 : ℤ[X]).natDegree)]
    simp

/-- A fixed positive exponent gives a nonzero integer resultant. -/
theorem periodObstruction_ne_zero {β : ℝ} (hβ : β ^ 3 = β + 1)
    (hgt : 1 < β) {t : ℕ} (ht : t ≠ 0) :
    periodObstruction t ≠ 0 := by
  let f := plastic.map (Int.castRingHom ℚ)
  let g : ℚ[X] := X ^ t - 1
  have hf : f.natDegree = 3 := plastic_rat_natDegree
  have hg : g.natDegree = t := by
    unfold g
    simpa using (natDegree_X_pow_sub_C (R := ℚ) (n := t) (r := 1))
  have hnot : ¬ f ∣ g := by
    intro hd
    have hp : aeval β f = 0 := by
      change aeval β (plastic.map (algebraMap ℤ ℚ)) = 0
      rw [Polynomial.aeval_map_algebraMap]
      exact evalAt_plastic hβ
    have hzero := (plastic_rat_irreducible.dvd_iff_aeval_eq_zero hp).mpr hd
    have hp : β ^ t - 1 = 0 := by simpa [g] using hzero
    exact (ne_of_gt (one_lt_pow₀ hgt ht)) (sub_eq_zero.mp hp)
  have hcop := (plastic_rat_irreducible.isCoprime_or_dvd g).resolve_right hnot
  have hr := resultant_ne_zero f g hcop
  rw [hf, hg] at hr
  have hmap : f.resultant g 3 t = (periodObstruction t : ℚ) := by
    unfold f g periodObstruction
    rw [← Polynomial.map_one (Int.castRingHom ℚ), ← Polynomial.map_X (Int.castRingHom ℚ),
        ← Polynomial.map_pow, ← Polynomial.map_sub, resultant_map_map]
    rfl
  intro hz
  exact hr (by simp [hmap, hz])

/-- Every finite-field root whose positive power is one forces the characteristic
    to divide the actual integer resultant. -/
theorem char_dvd_periodObstruction {K : Type*} [Field K] {p : ℕ} [CharP K p]
    {a : K} (ha : a ^ 3 = a + 1) {t : ℕ} (hat : a ^ t = 1) :
    (p : ℤ) ∣ periodObstruction t := by
  obtain ⟨u, v, _, _, h⟩ :=
    exists_mul_add_mul_eq_C_resultant plastic (X ^ t - 1)
      (by rw [plastic_natDegree])
      (by simpa using (natDegree_X_pow_sub_C (R := ℤ) (n := t) (r := 1)).le)
      (Or.inl (by decide : (3 : ℕ) ≠ 0))
  have hm := congrArg (evalAt a) h
  have hz : (periodObstruction t : K) = 0 := by
    simpa [periodObstruction, evalAt_plastic ha, hat] using hm.symm
  exact (CharP.intCast_eq_zero_iff K p _).mp hz

/-- Sum of absolute resultants is a single numerical exclusion certificate for
    every positive period up to a natural bound. -/
noncomputable def periodExclusionBound (M : ℕ) : ℕ :=
  ∑ t ∈ Finset.Icc 1 M, (periodObstruction t).natAbs

theorem no_small_period_power {β : ℝ} (hβ : β ^ 3 = β+1) (hgt : 1 < β)
    {K : Type*} [Field K] {p M t : ℕ} [CharP K p]
    {a : K} (ha : a ^ 3 = a+1) (ht : t ≠ 0)
    (hlarge : periodExclusionBound M < p) (hat : a^t=1) :
    M < t := by
  by_contra! htm
  have hdiv := char_dvd_periodObstruction ha hat
  have hdiv' : p ∣ (periodObstruction t).natAbs := by
    exact Int.natCast_dvd_natCast.mp (Int.dvd_natAbs.mpr hdiv)
  have hz : (periodObstruction t).natAbs ≠ 0 := by
    simp [periodObstruction_ne_zero hβ hgt ht]
  have hp := Nat.le_of_dvd (Nat.pos_of_ne_zero hz) hdiv'
  have hm : (periodObstruction t).natAbs ≤ periodExclusionBound M := by
    apply Finset.single_le_sum (f := fun i => (periodObstruction i).natAbs) (fun i _ => Nat.zero_le _)
    exact Finset.mem_Icc.mpr ⟨Nat.one_le_iff_ne_zero.mpr ht, htm⟩
  exact (not_le_of_gt hlarge) (hp.trans hm)

theorem plastic_third_root {K : Type*} [Field K] {b c : K}
    (hb : b ^ 3 = b+1) (hc : c ^ 3 = c+1) (hne : b ≠ c) :
    (-(b+c)) ^ 3 = -(b+c)+1 := by
  have hprod := plastic_third_product hb hc hne
  calc
    _ = -(b+c)+1 - (b^3-b-1) - (c^3-c-1) +
      3*((-(b+c))*b*c-1) := by ring
    _ = _ := by rw [hb, hc, hprod]; ring

/-- Explicit uniform exclusion for every bounded positive real greedy return
    at each sufficiently large characteristic with a nonfixed quadratic root. -/
theorem no_small_real_greedy_return {β : ℝ} (hβ : β ^ 3 = β+1)
    (hgt : 1 < β) {K : Type*} [Field K] [Fintype K] {p M : ℕ}
    [CharP K p] [Fact p.Prime] (hcard : Fintype.card K = p^2)
    {b : K} (hb : b^3 = b+1) (hne : b ≠ b^p)
    {s t : ℕ} (ht : t ≠ 0) (hlarge : periodExclusionBound M < p)
    (hreturn : greedyRemainder (β^(p+1)) (β-1) (s+t) =
      greedyRemainder (β^(p+1)) (β-1) s) :
    M < t := by
  have hc : (b^p)^3 = b^p+1 := by
    have h := congrArg (frobenius K p) hb
    simpa only [map_pow, map_add, map_one, frobenius_def] using h
  have ha := plastic_third_root hb hc hne
  have hord := real_greedy_return_period hβ hcard hb hne hreturn
  exact no_small_period_power hβ hgt ha ht hlarge (orderOf_dvd_iff_pow_eq_one.mp hord)

local instance : Fact (Nat.Prime 23) := ⟨by norm_num⟩

private theorem square_list_prod23 (l : List ℕ)
    (h : ∀ x ∈ l, IsSquare (x : ZMod 23)) :
    IsSquare (l.prod : ZMod 23) := by
  induction l with
  | nil => simp
  | cons x xs ih =>
    simp only [List.prod_cons, Nat.cast_mul]
    exact (h x (by simp)).mul (ih (fun y hy => h y (by simp [hy])))

/-- Euclid's argument specialized to a nonsquare residue class mod 23. -/
theorem exists_large_prime_nonsquare23 (L : ℕ) :
    ∃ p : ℕ, p.Prime ∧ L < p ∧ ¬ IsSquare (p : ZMod 23) := by
  let N := 46 * L.factorial - 1
  have hN : N + 1 = 46 * L.factorial := by
    dsimp [N]
    have h := Nat.factorial_pos L
    omega
  have hn : N ≠ 0 := by
    have h := Nat.factorial_pos L
    omega
  have hcast : (N : ZMod 23) = -1 := by
    have h := congrArg (fun x : ℕ => (x : ZMod 23)) hN
    push_cast at h
    have hz : (46 : ZMod 23) = 0 := by decide
    rw [hz, zero_mul] at h
    exact eq_neg_of_add_eq_zero_left h
  have hns : ¬ IsSquare (N : ZMod 23) := by
    rw [hcast, ZMod.exists_sq_eq_neg_one_iff]
    decide
  obtain ⟨p, hp, hpn⟩ : ∃ p ∈ N.primeFactorsList, ¬IsSquare (p : ZMod 23) := by
    by_contra H
    push Not at H
    have h := square_list_prod23 N.primeFactorsList H
    rw [Nat.prod_primeFactorsList hn] at h
    exact hns h
  have hprime := Nat.prime_of_mem_primeFactorsList hp
  have hdiv := Nat.dvd_of_mem_primeFactorsList hp
  refine ⟨p, hprime, ?_, hpn⟩
  by_contra! hle
  have hfac := hprime.dvd_factorial.mpr hle
  have hk : p ∣ N+1 := by rw [hN]; exact dvd_mul_of_dvd_right hfac 46
  have h1 : p ∣ 1 := (Nat.dvd_add_iff_right hdiv).2 hk
  exact hprime.not_dvd_one h1

/-- The discriminant -23 is nonsquare at arbitrarily large rational primes.
    This uses quadratic reciprocity and the elementary product construction. -/
theorem exists_large_prime_discriminant_nonsquare (L : ℕ) :
    ∃ p : ℕ, p.Prime ∧ L < p ∧ ¬IsSquare (-23 : ZMod p) := by
  obtain ⟨p, hp, hlarge, hn⟩ := exists_large_prime_nonsquare23 (max L 23)
  let _ : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hpodd : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left hp2
  have hleg : legendreSym 23 (p : ℤ) = -1 :=
    (legendreSym.eq_neg_one_iff' 23).mpr hn
  have hrec := legendreSym.quadratic_reciprocity' (p := 23) (q := p) (by decide) hp2
  have hneg : legendreSym p (-23) = -1 := by
    change legendreSym p 23 = (-1) ^ (11 * (p/2)) * legendreSym 23 (p:ℤ) at hrec
    rw [legendreSym.at_neg hp2, hrec, hleg, ZMod.χ₄_eq_neg_one_pow hpodd]
    have hpow : ((-1:ℤ)^(11*(p/2))) = (-1)^(p/2) := by
      rw [pow_mul]
      norm_num
    have hpow2 : ((-1:ℤ)^(p/2))^2 = 1 := by
      rw [← pow_mul, mul_comm (p/2) 2, pow_mul]
      norm_num
    rw [hpow, ← mul_assoc, ← pow_two, hpow2, one_mul]
  refine ⟨p, hp, lt_of_le_of_lt (le_max_left _ _) hlarge, ?_⟩
  simpa using (legendreSym.eq_neg_one_iff p).mp hneg

/-- Euclid with the actual cubic value, giving a large nonsquare prime carrying
    an actual root of the plastic polynomial in its prime field. -/
theorem exists_large_prime_root_nonsquare23 (L : ℕ) :
    ∃ p : ℕ, p.Prime ∧ L < p ∧ ¬ IsSquare (p : ZMod 23) ∧
      ∃ a : ZMod p, a^3 = a+1 := by
  let A := 46 * L.factorial
  let N := A * (A^2-1) - 1
  have hA : 46 ≤ A := by
    dsimp [A]
    have h := Nat.factorial_pos L
    omega
  have hA2 : 2 ≤ A^2 := by
    rw [pow_two]
    calc
      2 ≤ A := by omega
      _ ≤ A*A := by exact Nat.le_mul_of_pos_right _ (by omega)
  have hprod : 2 ≤ A*(A^2-1) := by
    calc
      2 ≤ A := by omega
      _ ≤ A*(A^2-1) := Nat.le_mul_of_pos_right _ (by omega)
  have hN : N+1 = A*(A^2-1) := by dsimp [N]; omega
  have hn : N ≠ 0 := by omega
  have hNA : N+A+1 = A^3 := by
    have H : A*(A^2-1) + A = A^3 := by
      rw [Nat.mul_sub_left_distrib, mul_one, show A^3 = A*A^2 by ring]
      have hle : A ≤ A*A^2 := Nat.le_mul_of_pos_right _ (by omega)
      omega
    omega
  have hcast : (N : ZMod 23) = -1 := by
    have h := congrArg (fun x : ℕ => (x : ZMod 23)) hNA
    push_cast at h
    have hz : (A : ZMod 23) = 0 := by
      dsimp [A]
      push_cast
      have h46 : (46 : ZMod 23) = 0 := by decide
      rw [h46, zero_mul]
    rw [hz, add_zero, zero_pow (by decide : (3:ℕ) ≠ 0)] at h
    exact eq_neg_of_add_eq_zero_left h
  have hns : ¬ IsSquare (N : ZMod 23) := by
    rw [hcast, ZMod.exists_sq_eq_neg_one_iff]
    decide
  obtain ⟨p, hp, hpn⟩ : ∃ p ∈ N.primeFactorsList, ¬IsSquare (p : ZMod 23) := by
    by_contra H
    push Not at H
    have h := square_list_prod23 N.primeFactorsList H
    rw [Nat.prod_primeFactorsList hn] at h
    exact hns h
  have hprime := Nat.prime_of_mem_primeFactorsList hp
  have hdiv := Nat.dvd_of_mem_primeFactorsList hp
  refine ⟨p, hprime, ?_, hpn, (A : ZMod p), ?_⟩
  · by_contra! hle
    have hfac := hprime.dvd_factorial.mpr hle
    have hAd : p ∣ A := dvd_mul_of_dvd_right hfac 46
    have hk : p ∣ N+1 := by rw [hN]; exact dvd_mul_of_dvd_left hAd _
    have h1 : p ∣ 1 := (Nat.dvd_add_iff_right hdiv).2 hk
    exact hprime.not_dvd_one h1
  · have h := congrArg (fun x : ℕ => (x : ZMod p)) hNA
    push_cast at h
    have hz : (N : ZMod p) = 0 := (ZMod.natCast_eq_zero_iff N p).mpr hdiv
    rw [hz, zero_add] at h
    exact h.symm

/-- For every bound, an odd prime above it with both a prime-field plastic root
    and nonsquare discriminant. -/
theorem exists_large_prime_root_discriminant_nonsquare (L : ℕ) :
    ∃ p : ℕ, p.Prime ∧ L < p ∧ 23 < p ∧ ¬IsSquare (-23 : ZMod p) ∧
      ∃ a : ZMod p, a^3 = a+1 := by
  obtain ⟨p, hp, hlarge, hn, ha⟩ := exists_large_prime_root_nonsquare23 (max L 23)
  let _ : Fact p.Prime := ⟨hp⟩
  have hp2 : p ≠ 2 := by omega
  have hpodd : p % 2 = 1 := (hp.eq_two_or_odd).resolve_left hp2
  have hleg : legendreSym 23 (p : ℤ) = -1 :=
    (legendreSym.eq_neg_one_iff' 23).mpr hn
  have hrec := legendreSym.quadratic_reciprocity' (p := 23) (q := p) (by decide) hp2
  have hneg : legendreSym p (-23) = -1 := by
    change legendreSym p 23 = (-1) ^ (11 * (p/2)) * legendreSym 23 (p:ℤ) at hrec
    rw [legendreSym.at_neg hp2, hrec, hleg, ZMod.χ₄_eq_neg_one_pow hpodd]
    have hpow : ((-1:ℤ)^(11*(p/2))) = (-1)^(p/2) := by
      rw [pow_mul]
      norm_num
    have hpow2 : ((-1:ℤ)^(p/2))^2 = 1 := by
      rw [← pow_mul, mul_comm (p/2) 2, pow_mul]
      norm_num
    rw [hpow, ← mul_assoc, ← pow_two, hpow2, one_mul]
  refine ⟨p,hp,lt_of_le_of_lt (le_max_left _ _) hlarge,
    lt_of_le_of_lt (le_max_right _ _) hlarge, ?_, ha⟩
  simpa using (legendreSym.eq_neg_one_iff p).mp hneg

/-- A root of the literal cubic makes the discriminant of the quadratic
    cofactor nonsquare whenever the full discriminant -23 is nonsquare. -/
theorem cofactor_discr_nonsquare {K : Type*} [Field K] {a : K}
    (ha : a^3 = a+1) (hns : ¬IsSquare (-23 : K)) :
    ¬IsSquare (QuadraticAlgebra.discr (1-a^2) (-a)) := by
  intro H
  apply hns
  have hdisc : (3*a^2-1)^2 * QuadraticAlgebra.discr (1-a^2) (-a) = (-23 : K) := by
    rw [QuadraticAlgebra.discr_def]
    calc
      _ = -27*(a^3-a)^2+4 := by ring
      _ = _ := by rw [ha]; ring
  rw [← hdisc, pow_two]
  exact (IsSquare.mul_self _).mul H

/-- Construction of a genuine quadratic finite field and its nonfixed root
    from a prime-field root and the nonsquare cubic discriminant. -/
theorem prime_root_no_small_greedy_return {β : ℝ} (hβ : β^3=β+1) (hgt : 1<β)
    {p M : ℕ} [Fact p.Prime] (hp : 23 < p)
    {a : ZMod p} (ha : a^3=a+1) (hns : ¬IsSquare (-23 : ZMod p))
    {s t : ℕ} (ht : t ≠ 0) (hlarge : periodExclusionBound M < p)
    (hreturn : greedyRemainder (β^(p+1)) (β-1) (s+t) =
      greedyRemainder (β^(p+1)) (β-1) s) : M < t := by
  let u : ZMod p := 1-a^2
  let v : ZMod p := -a
  let K := QuadraticAlgebra (ZMod p) u v
  let _ : NeZero (2 : ZMod p) := ⟨by
    intro hz
    have hd : p ∣ 2 := (ZMod.natCast_eq_zero_iff 2 p).mp (by exact hz)
    exact (not_le_of_gt (show 2 < p by omega)) (Nat.le_of_dvd (by decide) hd)⟩
  let _ : Fact (¬IsSquare (QuadraticAlgebra.discr u v)) :=
    ⟨cofactor_discr_nonsquare ha hns⟩
  let _ : Field K := inferInstanceAs (Field (QuadraticAlgebra (ZMod p) u v))
  let _ : CharP K p := charP_of_injective_ringHom
    (algebraMap (ZMod p) K).injective p
  let _ : Fintype K := Fintype.ofEquiv (ZMod p × ZMod p)
    (QuadraticAlgebra.equivProd u v).symm
  have hcard : Fintype.card K = p^2 := by
    rw [Fintype.card_congr (QuadraticAlgebra.equivProd u v), Fintype.card_prod,
      ZMod.card, pow_two]
  let b : K := QuadraticAlgebra.omega
  have hb2 : b^2 = algebraMap (ZMod p) K u + algebraMap (ZMod p) K v * b := by
    rw [pow_two]
    exact QuadraticAlgebra.omega_mul_omega_eq_algebraMap
  have ha' : (algebraMap (ZMod p) K a)^3 = algebraMap (ZMod p) K a + 1 := by
    simpa using congrArg (algebraMap (ZMod p) K) ha
  have hb : b^3 = b+1 := by
    have hquad : b^2 = 1 - (algebraMap (ZMod p) K a)^2 -
        algebraMap (ZMod p) K a * b := by
      dsimp [u, v] at hb2
      simpa [sub_eq_add_neg, neg_mul] using hb2
    calc
      b^3 = b*(b^2) := by ring
      _ = b*(1-(algebraMap (ZMod p) K a)^2-algebraMap (ZMod p) K a*b) := by rw [hquad]
      _ = b - algebraMap (ZMod p) K a * (b^2 + algebraMap (ZMod p) K a*b) := by ring
      _ = b+1 := by rw [hquad]; linear_combination ha'
  have hfixed (r : ZMod p) : (algebraMap (ZMod p) K r)^p =
      algebraMap (ZMod p) K r := by rw [← map_pow, ZMod.pow_card]
  have hne : b ≠ b^p := by
    intro hbp
    have hall (z : K) : z^p=z := by
      obtain ⟨x,y⟩ := z
      have hz : (⟨x,y⟩ : K) = algebraMap (ZMod p) K x + algebraMap (ZMod p) K y * b := by
        rw [QuadraticAlgebra.mk_eq_add_smul_omega, Algebra.smul_def]
      rw [hz, add_pow_char, mul_pow, hfixed, hfixed, ← hbp]
    let P : K[X] := X^p-X
    have hP : P ≠ 0 := FiniteField.X_pow_card_sub_X_ne_zero K (by omega)
    have hdegree : P.natDegree = p := FiniteField.X_pow_card_sub_X_natDegree_eq K (by omega)
    classical
    have hs : (Finset.univ : Finset K) ⊆ P.roots.toFinset := by
      intro z _
      apply Multiset.mem_toFinset.mpr
      rw [mem_roots hP]
      simp [Polynomial.IsRoot, P, hall]
    have hc : Fintype.card K ≤ P.natDegree := by
      calc
        Fintype.card K = (Finset.univ : Finset K).card := by simp
        _ ≤ P.roots.toFinset.card := Finset.card_le_card hs
        _ ≤ P.roots.card := Multiset.toFinset_card_le _
        _ ≤ P.natDegree := card_roots' _
    rw [hcard, hdegree, pow_two] at hc
    have hh : p < p*p := by
      calc
        p = p*1 := by simp
        _ < p*p := Nat.mul_lt_mul_of_pos_left (by omega) (by omega)
    exact (not_le_of_gt hh) hc
  exact no_small_real_greedy_return hβ hgt hcard hb hne ht hlarge hreturn

/-- For the actual real plastic root, positive real greedy returns are
    unbounded along an unbounded sequence of base powers. -/
theorem unbounded_real_greedy_returns {β : ℝ} (hβ : β^3=β+1) (hgt : 1<β)
    (M N : ℕ) :
    ∃ n : ℕ, N<n ∧ ∀ s t : ℕ, t ≠ 0 →
      greedyRemainder (β^n) (β-1) (s+t) = greedyRemainder (β^n) (β-1) s →
      M<t := by
  obtain ⟨p,hp,hlarge,h23,hns,a,ha⟩ :=
    exists_large_prime_root_discriminant_nonsquare (max N (periodExclusionBound M))
  let _ : Fact p.Prime := ⟨hp⟩
  refine ⟨p+1, by omega, ?_⟩
  intro s t ht hreturn
  exact prime_root_no_small_greedy_return hβ hgt h23 ha hns ht
    (lt_of_le_of_lt (le_max_right _ _) hlarge) hreturn

theorem exists_plastic_real_root :
    ∃ β : ℝ, 1<β ∧ β<2 ∧ β^3=β+1 := by
  let f : ℝ → ℝ := fun x => x^3-x-1
  have hcont : Continuous f := by unfold f; fun_prop
  have hz : (0 : ℝ) ∈ Set.Icc (f 1) (f 2) := by norm_num [f]
  obtain ⟨β, hmem, heq⟩ :=
    intermediate_value_Icc (by norm_num : (1:ℝ)≤2) hcont.continuousOn hz
  have hroot : β^3=β+1 := by dsimp [f] at heq; linear_combination heq
  refine ⟨β, lt_of_le_of_ne hmem.1 ?_, lt_of_le_of_ne hmem.2 ?_, hroot⟩
  · intro h; rw [← h] at hroot; norm_num at hroot
  · intro h; rw [h] at hroot; norm_num at hroot

/-- No uniform bound on the positive return periods of the actual greedy real
    process at a fixed real plastic root and seed in the open unit interval,
    even allowing an arbitrary preperiod and threshold power. -/
theorem exists_no_uniform_real_greedy_return :
    ∃ β : ℝ, 1<β ∧ β<2 ∧ β^3=β+1 ∧
      ¬ ∃ M N : ℕ, ∀ n : ℕ, N≤n → ∃ s t : ℕ, t≠0 ∧ t≤M ∧
        greedyRemainder (β^n) (β-1) (s+t) =
          greedyRemainder (β^n) (β-1) s := by
  obtain ⟨β,hgt,hlt,hβ⟩ := exists_plastic_real_root
  refine ⟨β,hgt,hlt,hβ,?_⟩
  rintro ⟨M,N,H⟩
  obtain ⟨n,hn,hreturn⟩ := unbounded_real_greedy_returns hβ hgt M N
  obtain ⟨s,t,ht,hle,heq⟩ := H n hn.le
  exact (not_le_of_gt (hreturn s t ht heq)) hle

/-- The other complex roots of the literal cubic lie strictly in the
    unit disk. This proves the contraction part of the Pisot property. -/
theorem plastic_other_root_norm_lt_one {β : ℝ} (hβ : β^3=β+1) (hgt : 1<β)
    {z : ℂ} (hz : z^3=z+1) (hne : z ≠ (β : ℂ)) : ‖z‖ < 1 := by
  have hβc : (β:ℂ)^3 = (β:ℂ)+1 := by exact_mod_cast hβ
  have hfac : (z-(β:ℂ))*(z^2+(β:ℂ)*z+((β:ℂ)^2-1)) = 0 := by
    calc
      _ = (z^3-z-1) - ((β:ℂ)^3-(β:ℂ)-1) := by ring
      _ = 0 := by rw [hz,hβc]; ring
  have hquad := (mul_eq_zero.mp hfac).resolve_left (sub_ne_zero.mpr hne)
  have hre := congrArg Complex.re hquad
  have him := congrArg Complex.im hquad
  simp [pow_two, Complex.mul_re, Complex.mul_im] at hre him
  have hβ6 : (6/5 : ℝ) < β := by
    by_contra! h
    have hx : β^3 ≤ (6/5 : ℝ)^3 := pow_le_pow_left₀ (by linarith) h 3
    nlinarith
  have hβsq : 4 < 3*β^2 := by
    have h := mul_pos (sub_pos.mpr hβ6) (show 0<β+6/5 by linarith)
    nlinarith
  have hiy : z.im ≠ 0 := by
    intro hzero
    rw [hzero] at hre
    nlinarith [sq_nonneg (2*z.re+β)]
  have hxy : 2*z.re+β=0 := by
    have h : z.im * (2*z.re+β) = 0 := by
      calc
        _ = z.re*z.im+z.im*z.re+β*z.im := by ring
        _ = 0 := by simpa [add_assoc,add_comm,add_left_comm] using him
    exact (mul_eq_zero.mp h).resolve_left hiy
  have hxmul := congrArg (fun t : ℝ => t*z.re) hxy
  have hnorm : Complex.normSq z = β^2-1 := by
    rw [Complex.normSq_apply]
    nlinarith
  have hprod : β*(β^2-1)=1 := by nlinarith
  have hlt : β^2-1<1 := by
    by_contra! h
    have H := mul_le_mul_of_nonneg_left h (show 0≤β by linarith)
    nlinarith
  rw [Complex.normSq_eq_norm_sq] at hnorm
  nlinarith [norm_nonneg z]

/-- Greedy real remainders stay in the half-open unit interval. -/
theorem greedyRemainder_interval (B y : ℝ) (hy : 0≤y ∧ y<1) (s : ℕ) :
    0 ≤ greedyRemainder B y s ∧ greedyRemainder B y s < 1 := by
  cases s with
  | zero => exact hy
  | succ s =>
    unfold greedyRemainder
    exact ⟨sub_nonneg.mpr (Int.floor_le _), by
      have h := Int.lt_floor_add_one (B*greedyRemainder B y s)
      linarith⟩

/-- Equality of the eventual greedy digit tail forces equality of the actual
    remainders. No convergence or unproved uniqueness of digit expansions is
    assumed: their difference scales as B^k and stays bounded. -/
theorem periodic_digits_return {B y : ℝ} (hB : 1<B) (hy : 0≤y ∧ y<1)
    {s t : ℕ}
    (hdigits : ∀ k : ℕ, greedyDigit B y (s+t+k) = greedyDigit B y (s+k)) :
    greedyRemainder B y (s+t) = greedyRemainder B y s := by
  have hdiff (k : ℕ) :
      greedyRemainder B y (s+t+k) - greedyRemainder B y (s+k) =
      B^k*(greedyRemainder B y (s+t)-greedyRemainder B y s) := by
    induction k with
    | zero => simp
    | succ k ih =>
      change (B * greedyRemainder B y (s+t+k) - (⌊B * greedyRemainder B y (s+t+k)⌋ : ℤ)) -
        (B * greedyRemainder B y (s+k) - (⌊B * greedyRemainder B y (s+k)⌋ : ℤ)) =
          B^(k+1)*(greedyRemainder B y (s+t)-greedyRemainder B y s)
      have h := hdigits k
      unfold greedyDigit at h
      rw [h, pow_succ]
      calc
        _ = B*(greedyRemainder B y (s+t+k)-greedyRemainder B y (s+k)) := by ring
        _ = _ := by rw [ih]; ring
  by_contra hneq
  have hd : 0 < |greedyRemainder B y (s+t)-greedyRemainder B y s| :=
    abs_pos.mpr (sub_ne_zero.mpr hneq)
  obtain ⟨k,hk⟩ := pow_unbounded_of_one_lt
    (1 / |greedyRemainder B y (s+t)-greedyRemainder B y s|) hB
  have hk' : 1 < B^k*|greedyRemainder B y (s+t)-greedyRemainder B y s| :=
    (div_lt_iff₀ hd).mp hk
  have habs := congrArg abs (hdiff k)
  rw [abs_mul, abs_of_nonneg (pow_nonneg (by linarith : 0≤B) _)] at habs
  have ha := greedyRemainder_interval B y hy (s+t+k)
  have hb := greedyRemainder_interval B y hy (s+k)
  have hlt : |greedyRemainder B y (s+t+k)-greedyRemainder B y (s+k)| < 1 := by
    rw [abs_lt]
    constructor <;> linarith
  linarith

/-- Exact source-shaped digit-period counterexample: one real algebraic integer
    of degree three, all its other conjugate roots contract, and no uniform
    bound on eventual periods of its fixed seed's greedy digit words. -/
theorem pisot_power_digit_period_refutation :
    ∃ β : ℝ, 1<β ∧ β<2 ∧ β^3=β+1 ∧
      (∀ z : ℂ, z^3=z+1 → z≠(β:ℂ) → ‖z‖<1) ∧
      ¬ ∃ M N : ℕ, ∀ n : ℕ, N≤n → ∃ s t : ℕ, t≠0 ∧ t≤M ∧
        ∀ k : ℕ, greedyDigit (β^n) (β-1) (s+t+k) =
          greedyDigit (β^n) (β-1) (s+k) := by
  obtain ⟨β,hgt,hlt,hβ⟩ := exists_plastic_real_root
  refine ⟨β,hgt,hlt,hβ,fun z hz hne => plastic_other_root_norm_lt_one hβ hgt hz hne,?_⟩
  rintro ⟨M,N,H⟩
  obtain ⟨n,hn,hreturn⟩ := unbounded_real_greedy_returns hβ hgt M (max N 1)
  have hn0 : n≠0 := by omega
  obtain ⟨s,t,ht,hle,hdigits⟩ := H n (le_of_lt (lt_of_le_of_lt (le_max_left _ _) hn))
  have hB : 1<β^n := one_lt_pow₀ hgt hn0
  have hy : (0:ℝ)≤β-1 ∧ β-1<1 := by constructor <;> linarith
  exact (not_le_of_gt (hreturn s t ht (periodic_digits_return hB hy hdigits))) hle

/-- Source-domain formulation of Akiyama--Hichri Conjecture 1 at q=1:
    a degree-three real algebraic integer with contracting complex conjugates,
    a fixed seed in Z[β]∩[0,1], and no uniform eventual digit-period bound. -/
theorem pisot_conjecture1_refuted :
    ∃ β : ℝ, 1<β ∧ IsIntegral ℤ β ∧ (minpoly ℚ β).natDegree=3 ∧
      (∀ z : ℂ, aeval z (minpoly ℚ β)=0 → z≠(β:ℂ) → ‖z‖<1) ∧
      β-1 ∈ Algebra.adjoin ℤ ({β} : Set ℝ) ∧ 0≤β-1 ∧ β-1≤1 ∧
      ¬ ∃ M N : ℕ, ∀ n : ℕ, N≤n → ∃ s t : ℕ, t≠0 ∧ t≤M ∧
        ∀ k : ℕ, greedyDigit (β^n) (β-1) (s+t+k) =
          greedyDigit (β^n) (β-1) (s+k) := by
  obtain ⟨β,hgt,hlt,hβ,hconj,hrefute⟩ := pisot_power_digit_period_refutation
  have hint : IsIntegral ℤ β := ⟨plastic,plastic_monic,evalAt_plastic hβ⟩
  have hmin : minpoly ℚ β = plastic.map (Int.castRingHom ℚ) := by
    symm
    apply minpoly.eq_of_irreducible_of_monic plastic_rat_irreducible
    · change aeval β (plastic.map (algebraMap ℤ ℚ)) = 0
      rw [Polynomial.aeval_map_algebraMap]
      exact evalAt_plastic hβ
    · exact plastic_monic.map _
  have hseed : β-1 ∈ Algebra.adjoin ℤ ({β} : Set ℝ) :=
    (Algebra.adjoin ℤ ({β} : Set ℝ)).sub_mem
      (Algebra.subset_adjoin (Set.mem_singleton β)) (Algebra.adjoin ℤ ({β} : Set ℝ)).one_mem
  refine ⟨β,hgt,hint,hmin ▸ plastic_rat_natDegree,?_,hseed,by linarith,by linarith,hrefute⟩
  intro z hz hne
  rw [hmin] at hz
  change aeval z (plastic.map (algebraMap ℤ ℚ)) = 0 at hz
  rw [Polynomial.aeval_map_algebraMap] at hz
  have hz' : z^3=z+1 := by
    simp [plastic] at hz
    linear_combination hz
  exact hconj z hz' hne

#print axioms pisot_conjecture1_refuted
#print axioms pisot_power_digit_period_refutation
#print axioms plastic_other_root_norm_lt_one
#print axioms greedyRemainder_interval
#print axioms periodic_digits_return
#print axioms exists_no_uniform_real_greedy_return
#print axioms exists_plastic_real_root
#print axioms unbounded_real_greedy_returns
#print axioms prime_root_no_small_greedy_return
#print axioms cofactor_discr_nonsquare
#print axioms exists_large_prime_root_nonsquare23
#print axioms exists_large_prime_root_discriminant_nonsquare
#print axioms exists_large_prime_nonsquare23
#print axioms exists_large_prime_discriminant_nonsquare
#print axioms plastic_natDegree
#print axioms plastic_third_root
#print axioms no_small_real_greedy_return
#print axioms no_small_period_power
#print axioms char_dvd_periodObstruction
#print axioms periodObstruction_ne_zero
#print axioms plastic_monic
#print axioms plastic_rat_natDegree
#print axioms real_greedy_return_period
#print axioms eval_greedyRemainder
#print axioms plastic_dvd_of_eval_zero
#print axioms plastic_rat_irreducible
#print axioms evalAt_X
#print axioms evalAt_C
#print axioms evalAt_plastic
#print axioms quadratic_frobenius_period
#print axioms plastic_third_product
#print axioms remainder_difference
#print axioms collision_period
#print axioms frobenius_period

end D5.S3.Arith.Recurrence.PlasticPisotPeriod
