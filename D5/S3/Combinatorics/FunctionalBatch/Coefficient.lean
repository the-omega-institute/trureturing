/- GID: D5/S3/Combinatorics/FunctionalBatch/Coefficient
   generality: G
   mirror-B: D5/B/S3/Combinatorics/FunctionalBatch/Coefficient
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: At order 2^ell with ell at least two and positive dimension, the direct coefficient is nonzero at total demand one above the projective count. -/

module

import Mathlib.Algebra.Field.Rat
public import Mathlib.Algebra.MvPolynomial.Coeff
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Data.Nat.Factorial.BigOperators
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.ZMod.Basic
public import Mathlib.NumberTheory.Padics.PadicVal.Basic

/-! Nonzero degree-(N + 1) coefficient for even-order projective counts. -/

namespace D5.S3.Combinatorics.FunctionalBatch.Coefficient


section

open scoped BigOperators

/-- The geometric sum 1 + q + ⋯ + q^(s-1) used for projective point counts. -/
@[expose] public def projectiveCount (q s : ℕ) : ℕ := ∑ i ∈ Finset.range s, q ^ i

private theorem projectiveCount_succ (q s : ℕ) :
    projectiveCount q (s + 1) = 1 + q * projectiveCount q s := by
  unfold projectiveCount
  rw [Finset.sum_range_succ', Finset.mul_sum]
  simp [pow_succ', Nat.add_comm]

local instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem padicValNat_factorial_split {n j : ℕ} (hj : j ≤ n) :
    padicValNat 2 (n - j).factorial + padicValNat 2 (n.descFactorial j) =
      padicValNat 2 n.factorial := by
  have factors_pos : ∀ i ∈ Finset.range j, 0 < n - i := fun i hi =>
    Nat.sub_pos_of_lt ((Finset.mem_range.mp hi : i < j).trans_le hj)
  have product_pos : 0 < n.descFactorial j := by
    rw [Nat.descFactorial_eq_prod_range]
    exact Finset.prod_pos factors_pos
  rw [← padicValNat.mul (Nat.factorial_ne_zero _) product_pos.ne',
    Nat.factorial_mul_descFactorial hj]

-- Halving the endpoints of (n - j, n] gives the interval of even factors
-- after removing one factor of two from each.
private theorem padicValNat_descFactorial_halve {n j : ℕ} (hj : j ≤ n) :
    padicValNat 2 (n.descFactorial j) =
      (n / 2 - (n - j) / 2) +
        padicValNat 2 ((n / 2).descFactorial (n / 2 - (n - j) / 2)) := by
  have full := padicValNat_factorial_split hj
  have half := padicValNat_factorial_split (n := n / 2)
    (Nat.sub_le (n / 2) ((n - j) / 2))
  have lowerEndpoint : n / 2 - (n / 2 - (n - j) / 2) = (n - j) / 2 := by omega
  rw [lowerEndpoint] at half
  rw [← padicValNat_mul_div_factorial (p := 2) n,
    ← padicValNat_mul_div_factorial (p := 2) (n - j),
    padicValNat_factorial_mul, padicValNat_factorial_mul] at full
  omega

-- Each extra binary place contributes at most the original interval length.
private theorem padicValNat_descFactorial_pow_mul_lt {ℓ m : ℕ}
    (bound : ∀ {k : ℕ}, 0 < k → k ≤ m → padicValNat 2 (m.descFactorial k) < ℓ * k)
    (a : ℕ) {j : ℕ} (hj₀ : 0 < j) (hj : j ≤ 2 ^ a * m) :
    padicValNat 2 ((2 ^ a * m).descFactorial j) < (a + ℓ) * j := by
  induction a generalizing j with
  | zero => simpa using bound hj₀ (by simpa using hj)
  | succ a ih =>
    rw [pow_succ', Nat.mul_assoc] at hj ⊢
    let top := 2 ^ a * m
    let k := (j + 1) / 2
    change j ≤ 2 * top at hj
    change padicValNat 2 ((2 * top).descFactorial j) < (a + 1 + ℓ) * j
    have hcount : 2 * top / 2 - (2 * top - j) / 2 = k := by omega
    rw [padicValNat_descFactorial_halve hj, hcount, show 2 * top / 2 = top by omega]
    have hbound := ih (j := k) (by omega) (show k ≤ top by omega)
    calc
      k + padicValNat 2 (top.descFactorial k) < k + (a + ℓ) * k :=
        Nat.add_lt_add_left hbound k
      _ = (a + 1 + ℓ) * k := by
        simp only [show a + 1 + ℓ = 1 + (a + ℓ) by omega, Nat.add_mul, Nat.one_mul]
      _ ≤ (a + 1 + ℓ) * j := Nat.mul_le_mul_left _ (by omega)

/-- The two-adic valuation of the length-j falling factorial at N_s is below ℓj. -/
private theorem padicValNat_projectiveCount_descFactorial_lt {ℓ s j : ℕ}
    (hℓ : 2 ≤ ℓ) (hs : 1 ≤ s) (hj₀ : 1 ≤ j) (hj : j ≤ projectiveCount (2 ^ ℓ) s) :
    padicValNat 2 ((projectiveCount (2 ^ ℓ) s).descFactorial j) < ℓ * j := by
  have hℓ₀ : 0 < ℓ := by omega
  induction s, hs using Nat.le_induction generalizing j with
  | base =>
    have hj₁ : j = 1 := by simpa [projectiveCount] using Nat.le_antisymm hj hj₀
    simpa [hj₁, projectiveCount] using hℓ₀
  | succ s hs ih =>
    have hpow : (2 : ℕ) ^ ℓ = 2 * 2 ^ (ℓ - 1) := by
      conv_lhs => rw [show ℓ = (ℓ - 1) + 1 by omega, pow_succ']
    let top := 2 ^ (ℓ - 1) * projectiveCount (2 ^ ℓ) s
    let k := j / 2
    have htop : projectiveCount (2 ^ ℓ) (s + 1) = 2 * top + 1 := by
      rw [projectiveCount_succ]
      nth_rw 1 [hpow]
      rw [Nat.mul_assoc, Nat.add_comm]
    rw [htop] at hj ⊢
    have hcount : (2 * top + 1) / 2 - (2 * top + 1 - j) / 2 = k := by omega
    rw [padicValNat_descFactorial_halve hj, hcount, show (2 * top + 1) / 2 = top by omega]
    by_cases hk : 0 < k
    · have hbound := padicValNat_descFactorial_pow_mul_lt (ℓ := ℓ)
        (fun {i} hi hle => ih (j := i) hi hle) (ℓ - 1) hk (show k ≤ top by omega)
      calc
        k + padicValNat 2 (top.descFactorial k) < k + (ℓ - 1 + ℓ) * k :=
          Nat.add_lt_add_left hbound k
        _ = ℓ * (2 * k) := by
          rw [← Nat.mul_assoc, ← show 1 + (ℓ - 1 + ℓ) = ℓ * 2 by omega]
          simp only [Nat.add_mul, Nat.one_mul]
        _ ≤ ℓ * j := Nat.mul_le_mul_left _ (by omega)
    · have hk₀ : k = 0 := by omega
      simpa [hk₀] using Nat.mul_pos hℓ₀ hj₀

/-- For degree N_s + 1, every correction length 1 ≤ j ≤ N_s has valuation below ℓj. -/
private theorem padicValNat_projectiveCount_succ_descFactorial_lt {ℓ s j : ℕ}
    (hℓ : 2 ≤ ℓ) (hs : 1 ≤ s) (hj₀ : 1 ≤ j) (hj : j ≤ projectiveCount (2 ^ ℓ) s) :
    padicValNat 2 ((projectiveCount (2 ^ ℓ) s + 1).descFactorial j) < ℓ * j := by
  let n := projectiveCount (2 ^ ℓ) s
  have hn : padicValNat 2 (n + 1) = 1 := by
    obtain ⟨r, rfl⟩ : ∃ r, s = r + 1 := ⟨s - 1, by omega⟩
    have hpow : (2 : ℕ) ^ ℓ = 4 * 2 ^ (ℓ - 2) := by
      conv_lhs => rw [show ℓ = 2 + (ℓ - 2) by omega, pow_add]
      rfl
    let m := 2 ^ (ℓ - 2) * projectiveCount (2 ^ ℓ) r
    have heq : n + 1 = 2 * (2 * m + 1) := by
      change projectiveCount (2 ^ ℓ) (r + 1) + 1 = _
      rw [projectiveCount_succ]
      nth_rw 1 [hpow]
      rw [Nat.mul_assoc]
      change 1 + 4 * m + 1 = _
      omega
    rw [heq, padicValNat.mul (by decide) (by omega), padicValNat_self,
      padicValNat.eq_zero_of_not_dvd (show ¬ 2 ∣ 2 * m + 1 by omega), Nat.add_zero]
  obtain ⟨k, rfl⟩ : ∃ k, j = k + 1 := ⟨j - 1, by omega⟩
  change padicValNat 2 ((n + 1).descFactorial (k + 1)) < ℓ * (k + 1)
  have hk : k ≤ n := by omega
  rw [Nat.succ_descFactorial_succ,
    padicValNat.mul (Nat.succ_ne_zero _) (Nat.descFactorial_pos.mpr hk).ne', hn]
  cases k with
  | zero => simpa using (show 1 < ℓ by omega)
  | succ k =>
    have hbound : padicValNat 2 (n.descFactorial (k + 1)) < ℓ * (k + 1) :=
      padicValNat_projectiveCount_descFactorial_lt hℓ hs (Nat.succ_pos k) hk
    rw [Nat.mul_add, Nat.mul_one]
    omega

end

section

open scoped BigOperators
open Finset MvPolynomial

variable {P ι : Type*} [Fintype P] [Fintype ι]

private abbrev Choice (H : ι → Finset P) := (h : ι) → Option ↥(H h)

private noncomputable def correctionCount {H : ι → Finset P} (a : Choice H) : ℕ :=
  (univ.filter fun h => (a h).isSome).card

private noncomputable def localExponent (H : ι → Finset P) (a : Choice H) (h : ι) : P →₀ ℕ :=
  match a h with
  | none => 0
  | some p => Finsupp.single p.val 1

private noncomputable def exponent {H : ι → Finset P} (a : Choice H) : P →₀ ℕ :=
  ∑ h, localExponent H a h

omit [Fintype P] in
private theorem correctionCount_le {H : ι → Finset P} (a : Choice H) :
    correctionCount a ≤ Fintype.card ι :=
  card_le_univ _

omit [Fintype P] in
private theorem correctionCount_eq_zero {H : ι → Finset P} (a : Choice H)
    (ha : correctionCount a = 0) : a = fun _ => none := by
  funext h
  have hempty : (univ.filter fun h => (a h).isSome) = ∅ := card_eq_zero.mp ha
  cases hh : a h with
  | none => rfl
  | some p =>
    have hmem : h ∈ univ.filter (fun h => (a h).isSome) := by simp [hh]
    simp [hempty] at hmem

private theorem exponent_weight {H : ι → Finset P} (a : Choice H) :
    (exponent a).sum (fun _ k => k) = correctionCount a := by
  classical
  have loc (h : ι) :
      ∑ p : P, localExponent H a h p = if (a h).isSome then 1 else 0 := by
    rw [← Finsupp.sum_fintype (localExponent H a h) (fun _ k => k) (fun _ => rfl)]
    cases hh : a h <;> simp [localExponent, hh, Finsupp.sum_single_index]
  rw [Finsupp.sum_fintype _ (fun _ k => k) (fun _ => rfl)]
  unfold exponent correctionCount
  simp_rw [Finsupp.finsetSum_apply]
  rw [sum_comm]
  simp_rw [loc]
  rw [← sum_filter, ← card_eq_sum_ones]

/-- The leading variable sum times the product indexed by the subsets. -/
@[expose] public noncomputable def directCoefficientPolynomial
    (H : ι → Finset P) (q : ℤ) : MvPolynomial P ℤ :=
  let x : MvPolynomial P ℤ := ∑ p : P, X p
  x * ∏ h : ι, (x - C q * ∑ p ∈ H h, X p)

open scoped Classical in
private theorem directCoefficientPolynomial_expand (H : ι → Finset P) (q : ℤ) :
    let x : MvPolynomial P ℤ := ∑ p : P, X p
    directCoefficientPolynomial H q = ∑ a : Choice H,
      monomial (exponent a) ((-q) ^ correctionCount a) *
        x ^ (Fintype.card ι + 1 - correctionCount a) := by
  classical
  intro x
  let localTerm (h : ι) (o : Option ↥(H h)) : MvPolynomial P ℤ :=
    match o with
    | none => x
    | some p => C (-q) * X p.val
  have localSum (h : ι) :
      (∑ o, localTerm h o) = x - C q * ∑ p ∈ H h, X p := by
    rw [Fintype.sum_option]
    simp only [localTerm]
    rw [← Finset.mul_sum, Finset.sum_coe_sort, map_neg, neg_mul, sub_eq_add_neg]
  change x * ∏ h : ι, (x - C q * ∑ p ∈ H h, X p) = _
  simp_rw [← localSum]
  rw [Fintype.prod_sum, Finset.mul_sum]
  apply sum_congr rfl
  intro a _
  have factor (h : ι) :
      localTerm h (a h) =
        (if (a h).isSome then 1 else x) *
          monomial (localExponent H a h) (if (a h).isSome then -q else 1) := by
    cases hh : a h <;>
      simp [localTerm, localExponent, hh, ← C_mul_X_eq_monomial]
  have hc :
      (univ.filter fun h => ¬(a h).isSome).card = Fintype.card ι - correctionCount a := by
    have h := card_filter_add_card_filter_not (s := (univ : Finset ι))
      (fun h => (a h).isSome)
    rw [card_univ] at h
    change correctionCount a + _ = _ at h
    omega
  have hx : (∏ h : ι, if (a h).isSome then 1 else x) =
      x ^ (Fintype.card ι - correctionCount a) := by
    rw [prod_ite, prod_const_one, one_mul, prod_const, hc]
  have hq : (∏ h : ι, if (a h).isSome then -q else 1) = (-q) ^ correctionCount a := by
    rw [prod_ite, prod_const_one, mul_one, prod_const]
    rfl
  have hj := correctionCount_le a
  simp_rw [factor]
  rw [prod_mul_distrib, hx, ← monomial_sum_prod, hq]
  calc
    _ = monomial (exponent a) ((-q) ^ correctionCount a) *
        (x * x ^ (Fintype.card ι - correctionCount a)) := by
          unfold exponent
          ac_rfl
    _ = _ := by rw [← pow_succ', show Fintype.card ι - correctionCount a + 1 =
      Fintype.card ι + 1 - correctionCount a by omega]

private theorem shifted_weight {b c : P →₀ ℕ} (hbc : b ≤ c) :
    (c - b).sum (fun _ k => k) = c.sum (fun _ k => k) - b.sum (fun _ k => k) := by
  classical
  simp only [Finsupp.sum_fintype _ (fun _ k => k) (fun _ => rfl), Finsupp.tsub_apply]
  exact sum_tsub_distrib univ fun p _ => Finsupp.le_def.mp hbc p

private theorem multinomial_cancel (b c : P →₀ ℕ) (hbc : b ≤ c) :
    (c.sum fun _ k => k).descFactorial (b.sum fun _ k => k) * (c - b).multinomial =
      (∏ p : P, (c p).descFactorial (b p)) * c.multinomial := by
  classical
  let d := c - b
  let n := c.sum fun _ k => k
  let j := b.sum fun _ k => k
  let B := ∏ p : P, (c p).descFactorial (b p)
  have hj : j ≤ n := by
    simp only [j, n, Finsupp.sum_fintype _ (fun _ k => k) (fun _ => rfl)]
    exact sum_le_sum fun p _ => Finsupp.le_def.mp hbc p
  have factorialProduct : (∏ p : P, (d p).factorial) * B =
      ∏ p : P, (c p).factorial := by
    rw [show B = ∏ p : P, (c p).descFactorial (b p) from rfl, ← prod_mul_distrib]
    exact prod_congr rfl fun p _ =>
      Nat.factorial_mul_descFactorial (Finsupp.le_def.mp hbc p)
  have spec (f : P →₀ ℕ) :
      (∏ p : P, (f p).factorial) * f.multinomial = (f.sum fun _ k => k).factorial := by
    rw [Finsupp.multinomial_eq_of_support_subset (subset_univ _),
      Finsupp.sum_fintype _ (fun _ k => k) (fun _ => rfl)]
    exact Nat.multinomial_spec univ f
  have hd : (d.sum fun _ k => k) = n - j := shifted_weight hbc
  change n.descFactorial j * d.multinomial = B * c.multinomial
  apply Nat.mul_left_cancel (Nat.prod_factorial_pos univ d)
  calc
    _ = ((∏ p : P, (d p).factorial) * d.multinomial) * n.descFactorial j := by ac_rfl
    _ = n.factorial := by rw [spec d, hd, Nat.factorial_mul_descFactorial hj]
    _ = (∏ p : P, (c p).factorial) * c.multinomial := (spec c).symm
    _ = _ := by rw [← factorialProduct, mul_assoc]

private theorem multinomial_pos (c : P →₀ ℕ) : 0 < c.multinomial := by
  rw [Finsupp.multinomial_eq_of_support_subset (subset_univ _)]
  exact Nat.multinomial_pos _ _

private theorem coeff_expansionTerm (H : ι → Finset P) (q : ℤ)
    (a : Choice H) (c : P →₀ ℕ)
    (hc : c.sum (fun _ k => k) = Fintype.card ι + 1) :
    let x : MvPolynomial P ℤ := ∑ p : P, X p
    (monomial (exponent a) ((-q) ^ correctionCount a) *
      x ^ (Fintype.card ι + 1 - correctionCount a)).coeff c =
        if exponent a ≤ c then (-q) ^ correctionCount a * ((c - exponent a).multinomial : ℤ)
        else 0 := by
  classical
  intro x
  rw [coeff_monomial_mul']
  split_ifs with hbc
  · have hd := shifted_weight hbc
    rw [hc, exponent_weight a] at hd
    change (-q) ^ correctionCount a * ((∑ p : P, X p) ^
      (Fintype.card ι + 1 - correctionCount a) : MvPolynomial P ℤ).coeff (c - exponent a) = _
    rw [coeff_sum_X_pow_of_fintype, ite_eq_left hd]
  · rfl

open scoped Classical in
private theorem normalized_expansion (H : ι → Finset P) (q : ℤ) (c : P →₀ ℕ)
    (hc : c.sum (fun _ k => k) = Fintype.card ι + 1) :
    ((directCoefficientPolynomial H q).coeff c : ℚ) / (c.multinomial : ℚ) =
      ∑ a : Choice H, if exponent a ≤ c then
        (-(q : ℚ)) ^ correctionCount a *
          (∏ p : P, (c p).descFactorial (exponent a p) : ℕ) /
          ((Fintype.card ι + 1).descFactorial (correctionCount a) : ℚ)
        else 0 := by
  classical
  have div_sum (f : Choice H → ℚ) (m : ℚ) :
      (∑ a, f a) / m = ∑ a, f a / m := by
    simp only [div_eq_mul_inv, sum_mul]
  rw [directCoefficientPolynomial_expand, coeff_sum, Int.cast_sum, div_sum]
  refine sum_congr rfl fun a _ => ?_
  rw [coeff_expansionTerm H q a c hc]
  split_ifs with hbc
  · have hm : (c.multinomial : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (multinomial_pos c).ne'
    have hj := (correctionCount_le a).trans (Nat.le_succ _)
    have hden :
        ((Fintype.card ι + 1).descFactorial (correctionCount a) : ℚ) ≠ 0 :=
      Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr hj).ne'
    have hcancel := multinomial_cancel (exponent a) c hbc
    rw [hc, exponent_weight a] at hcancel
    have hcast := congrArg (fun k : ℕ => (k : ℚ)) hcancel
    simp only [Nat.cast_mul] at hcast
    simp only [Int.cast_mul, Int.cast_pow, Int.cast_neg, Int.cast_natCast]
    apply (div_eq_div_iff hm hden).2
    calc
      _ = (-(q : ℚ)) ^ correctionCount a *
          (((Fintype.card ι + 1).descFactorial (correctionCount a) : ℚ) *
            ((c - exponent a).multinomial : ℚ)) := by
              simp only [mul_comm, mul_left_comm]
      _ = _ := by rw [hcast, mul_assoc]
  · simp

private theorem oddPart_descFactorial_mul {n N j : ℕ} (hj : j ≤ N) :
    ordCompl[2] (n.descFactorial N) =
      ordCompl[2] (n.descFactorial j) *
        ordCompl[2] ((n - j).descFactorial (N - j)) := by
  rw [← Nat.descFactorial_mul_descFactorial (n := n) hj, Nat.ordCompl_mul, mul_comm]

private theorem scaled_normalized_term {n N j ℓ B : ℕ}
    (hj : j ≤ N) (hN : N ≤ n) (hv : padicValNat 2 (n.descFactorial j) ≤ ℓ * j) :
    (↑(ordCompl[2] (n.descFactorial N)) : ℚ) *
      ((-((2 : ℚ) ^ ℓ)) ^ j * (B : ℚ) / (n.descFactorial j : ℚ)) =
      (((-1 : ℤ) ^ j * 2 ^ (ℓ * j - padicValNat 2 (n.descFactorial j)) *
        (↑(ordCompl[2] ((n - j).descFactorial (N - j))) : ℤ) * (B : ℤ)) : ℚ) := by
  let v := padicValNat 2 (n.descFactorial j)
  let O := ordCompl[2] (n.descFactorial j)
  let W := ordCompl[2] ((n - j).descFactorial (N - j))
  have hden : (n.descFactorial j : ℚ) ≠ 0 :=
    Nat.cast_ne_zero.mpr (Nat.descFactorial_pos.mpr (hj.trans hN)).ne'
  have hsplit : 2 ^ v * O = n.descFactorial j := by
    simpa only [v, O, ← Nat.factorization_def _ Nat.prime_two] using
      Nat.ordProj_mul_ordCompl_eq_self (n.descFactorial j) 2
  have hcast := congrArg (fun k : ℕ => (k : ℚ)) hsplit
  push_cast at hcast
  have hpower : (-((2 : ℚ) ^ ℓ)) ^ j = (-1) ^ j * 2 ^ v * 2 ^ (ℓ * j - v) := by
    rw [neg_eq_neg_one_mul, mul_pow, ← pow_mul, mul_assoc, ← pow_add, Nat.add_sub_of_le hv]
  rw [oddPart_descFactorial_mul hj, ← mul_div_assoc]
  push_cast
  apply (div_eq_iff hden).2
  change (O : ℚ) * (W : ℚ) * ((-((2 : ℚ) ^ ℓ)) ^ j * B) =
    (-1 : ℚ) ^ j * 2 ^ (ℓ * j - v) * W * B * (n.descFactorial j : ℚ)
  rw [← hcast, hpower]
  simp only [mul_comm, mul_left_comm, mul_assoc]

/-- The normalized coefficient has an odd numerator with the common positive odd
denominator given by the odd part of the longest descending factorial. -/
private theorem directCoefficient_normalized_odd (H : ι → Finset P) (ℓ : ℕ) (c : P →₀ ℕ)
    (hc : c.sum (fun _ k => k) = Fintype.card ι + 1)
    (hval : ∀ j : ℕ, 0 < j → j ≤ Fintype.card ι →
      padicValNat 2 ((Fintype.card ι + 1).descFactorial j) < ℓ * j) :
    let L : ℕ := ordCompl[2] ((Fintype.card ι + 1).descFactorial (Fintype.card ι))
    0 < L ∧ Odd L ∧ ∃ U : ℤ, Odd U ∧
      ((directCoefficientPolynomial H (2 ^ ℓ)).coeff c : ℚ) / (c.multinomial : ℚ) =
        (U : ℚ) / (L : ℚ) := by
  classical
  intro L
  let N := Fintype.card ι
  let n := N + 1
  have hN : N ≤ n := Nat.le_succ _
  have hdesc : n.descFactorial N ≠ 0 := (Nat.descFactorial_pos.mpr hN).ne'
  have hL : 0 < L := Nat.ordCompl_pos 2 hdesc
  have hLodd : Odd L :=
    Nat.not_even_iff_odd.mp (mt even_iff_two_dvd.mp (Nat.not_dvd_ordCompl Nat.prime_two hdesc))
  let a₀ : Choice H := fun _ => none
  let Uterm (a : Choice H) : ℤ :=
    let j := correctionCount a
    if exponent a ≤ c then
      (-1) ^ j * 2 ^ (ℓ * j - padicValNat 2 (n.descFactorial j)) *
        (↑(ordCompl[2] ((n - j).descFactorial (N - j))) : ℤ) *
        (∏ p : P, (c p).descFactorial (exponent a p) : ℕ)
    else 0
  have hj₀ : correctionCount a₀ = 0 := by
    simp [correctionCount, a₀]
  have hb₀ : exponent a₀ = 0 := by
    simp [exponent, localExponent, a₀]
  have hbase : Uterm a₀ = (L : ℤ) := by
    simp [Uterm, hj₀, hb₀, L, n, N]
  have hzero (a : Choice H) (ha : a ≠ a₀) : (Uterm a : ZMod 2) = 0 := by
    have hj : 0 < correctionCount a :=
      Nat.pos_of_ne_zero fun h => ha (correctionCount_eq_zero a h)
    have hpositive : 0 < ℓ * correctionCount a - padicValNat 2 (n.descFactorial (correctionCount a)) :=
      Nat.sub_pos_of_lt (hval _ hj (correctionCount_le a))
    unfold Uterm
    dsimp only
    split_ifs
    · have htwo : (2 : ZMod 2) = 0 := ZMod.natCast_self 2
      simp only [Int.cast_mul, Int.cast_pow, Int.cast_ofNat, htwo, zero_pow hpositive.ne',
        mul_zero, zero_mul]
    · simp
  have hU : Odd (∑ a, Uterm a) := by
    apply ZMod.intCast_eq_one_iff_odd.mp
    rw [Int.cast_sum, ← sum_erase_add univ (fun a => (Uterm a : ZMod 2)) (mem_univ a₀)]
    have herase : (∑ a ∈ univ.erase a₀, (Uterm a : ZMod 2)) = 0 :=
      sum_eq_zero fun a ha => hzero a (mem_erase.mp ha).1
    rw [herase, zero_add, hbase, Int.cast_natCast]
    exact hLodd.natCast_zmod_two
  refine ⟨hL, hLodd, ∑ a, Uterm a, hU, ?_⟩
  apply (eq_div_iff (Nat.cast_ne_zero.mpr hL.ne')).2
  rw [mul_comm, normalized_expansion H _ c hc, mul_sum, Int.cast_sum]
  simp only [Int.cast_pow, Int.cast_ofNat]
  refine sum_congr rfl fun a _ => ?_
  have hv : padicValNat 2 (n.descFactorial (correctionCount a)) ≤ ℓ * correctionCount a := by
    by_cases hj : correctionCount a = 0
    · simp [hj, padicValNat_one_right]
    · exact (hval _ (Nat.pos_of_ne_zero hj) (correctionCount_le a)).le
  unfold Uterm
  dsimp only
  split_ifs
  · simp only [Int.cast_mul, Int.cast_pow]
    exact scaled_normalized_term (correctionCount_le a) hN hv
      (B := ∏ p : P, (c p).descFactorial (exponent a p))
  · simp

/-- Every degree-`N + 1` coefficient is nonzero when the correction denominators
have strictly smaller two-adic valuation than their corresponding powers of `q`. -/
private theorem directCoefficient_ne_zero (H : ι → Finset P) (ℓ : ℕ) (c : P →₀ ℕ)
    (hc : c.sum (fun _ k => k) = Fintype.card ι + 1)
    (hval : ∀ j : ℕ, 0 < j → j ≤ Fintype.card ι →
      padicValNat 2 ((Fintype.card ι + 1).descFactorial j) < ℓ * j) :
    (directCoefficientPolynomial H (2 ^ ℓ)).coeff c ≠ 0 := by
  obtain ⟨hL, _, U, hUodd, heq⟩ := directCoefficient_normalized_odd H ℓ c hc hval
  intro hz
  have huneq : U ≠ 0 := by
    intro h
    simp [h] at hUodd
  rw [hz, Int.cast_zero, zero_div] at heq
  exact div_ne_zero (Int.cast_ne_zero.mpr huneq) (Nat.cast_ne_zero.mpr hL.ne') heq.symm

/-- The degree-`N + 1` nonvanishing theorem at the projective count. The subsets
are arbitrary and their index type has cardinality `N = projectiveCount (2 ^ ℓ) s`. -/
public theorem directCoefficient_ne_zero_of_card_eq_projectiveCount
    (H : ι → Finset P) {ℓ s : ℕ} (hℓ : 2 ≤ ℓ) (hs : 1 ≤ s)
    (hcard : Fintype.card ι = projectiveCount (2 ^ ℓ) s) (c : P →₀ ℕ)
    (hc : c.sum (fun _ k => k) = Fintype.card ι + 1) :
    (directCoefficientPolynomial H (2 ^ ℓ)).coeff c ≠ 0 := by
  refine directCoefficient_ne_zero H ℓ c hc fun j hj hupper => ?_
  rw [hcard] at hupper ⊢
  exact padicValNat_projectiveCount_succ_descFactorial_lt hℓ hs hj hupper

end

end D5.S3.Combinatorics.FunctionalBatch.Coefficient
