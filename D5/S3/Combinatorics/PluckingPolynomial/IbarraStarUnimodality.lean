/- GID: D5/S3/Combinatorics/PluckingPolynomial/IbarraStarUnimodality
   generality: G
   mirror-B: D5/B/S3/Combinatorics/PluckingPolynomial/IbarraStarUnimodality
   mirror-E: none(waiver:unbounded-symbolic-proof)
   anchors: [mathlib/module/Mathlib.Algebra.Polynomial.Coeff]
   utility: none
   digest: The coefficients of the delayed plucking polynomial of every finite plane star with delays 1 or 2 are unimodal. -/

import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Data.Int.Order.Basic
import Mathlib.Algebra.Polynomial.Coeff
import Mathlib.Algebra.BigOperators.Fin

/-!
# Unimodality of the delayed plucking polynomial of a plane star

Conjecture 4.1 in Ibarra, Landry, Montoya-Vega and Przytycki,
[arXiv:2311.18059v1](https://arxiv.org/pdf/2311.18059v1#page=12).

The recursion in Definition 1.7 sums over leaves of delay one. On a star the
index of a ray counts the rays on its right. Every remaining ray is already
a leaf, so deletion restricts the order and decreases each surviving delay
with lower bound one. As illustrated by Example 1.8, mixed delays permit
plucking whenever there is a delay-one leaf.

For a nonempty star with delays one or two, the delays become one after
the first pluck. The polynomial therefore factors as in Proposition 2.5.
The first uniform convolution is unimodal by the signs of its successive
differences. Further uniform convolutions preserve unimodality.
-/

open scoped BigOperators
open Polynomial

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Combinatorics.PluckingPolynomial.IbarraStarUnimodality

/-- Weak rise up to a peak followed by weak fall, on the zero-extended index line. -/
private def Unimodal (a : ℤ → ℤ) : Prop :=
  ∃ m : ℤ, (∀ i j : ℤ, i ≤ j → j ≤ m → a i ≤ a j) ∧
    (∀ i j : ℤ, m ≤ i → i ≤ j → a j ≤ a i)

private theorem unimodal_of_steps {a : ℤ → ℤ} (m : ℤ)
    (up : ∀ k ≤ m, a (k - 1) ≤ a k)
    (down : ∀ k, m < k → a k ≤ a (k - 1)) : Unimodal a := by
  have chain (b : ℤ → ℤ) (i : ℤ) (d : ℕ)
      (h : ∀ k, i < k → k ≤ i + (d : ℤ) → b (k - 1) ≤ b k) :
      b i ≤ b (i + (d : ℤ)) := by
    induction d with
    | zero => simp
    | succ d ih =>
      have h₁ : b i ≤ b (i + (d : ℤ)) :=
        ih (fun k hk hkd => h k hk (by omega))
      have h₂ := h (i + ((d + 1 : ℕ) : ℤ)) (by omega) le_rfl
      have e : i + ((d + 1 : ℕ) : ℤ) - 1 = i + (d : ℤ) := by omega
      rw [e] at h₂
      exact h₁.trans h₂
  refine ⟨m, ?_, ?_⟩
  · intro i j hij hj
    obtain ⟨d, rfl⟩ := Int.le.dest hij
    exact chain a i d (fun k _ hk => up k (hk.trans hj))
  · intro i j hi hij
    obtain ⟨d, rfl⟩ := Int.le.dest hij
    have h := chain (fun k => -a k) i d (fun k hk _ => by
      have := down k (lt_of_le_of_lt hi hk)
      omega)
    omega

/-- Convolution with the coefficient sequence of (1+q+\cdots+q^{r-1}). -/
private def window (r : ℕ) (a : ℤ → ℤ) (k : ℤ) : ℤ :=
  ∑ j ∈ Finset.range r, a (k - (j : ℤ))

private theorem window_step (r : ℕ) (a : ℤ → ℤ) (k : ℤ) :
    window r a k - window r a (k - 1) = a k - a (k - (r : ℤ)) := by
  let f : ℕ → ℤ := fun j => a (k - (j : ℤ))
  have h := (Finset.sum_range_succ f r).symm.trans (Finset.sum_range_succ' f r)
  have shift (j : ℕ) : k - 1 - (j : ℤ) = k - ((j + 1 : ℕ) : ℤ) := by omega
  have h0 : f 0 = a k := by simp [f]
  simp only [window, shift]
  rw [← h0]
  change (∑ j ∈ Finset.range r, f j) - (∑ j ∈ Finset.range r, f (j + 1)) =
    f 0 - f r
  omega

private theorem peak_of_middle {b : ℤ → ℤ} (lo : ℤ) (width : ℕ)
    (up : ∀ k ≤ lo, b (k - 1) ≤ b k)
    (down : ∀ k, lo + (width : ℤ) < k → b k ≤ b (k - 1))
    (mid : ∀ i j : ℤ, lo < i → i ≤ j → j ≤ lo + (width : ℤ) →
      b j - b (j - 1) ≤ b i - b (i - 1)) : Unimodal b := by
  induction width generalizing lo with
  | zero =>
    exact unimodal_of_steps lo up (fun k hk => down k (by omega))
  | succ width ih =>
    by_cases h : b lo ≤ b (lo + 1)
    · apply ih (lo + 1)
      · intro k hk
        by_cases hkl : k ≤ lo
        · exact up k hkl
        · have e : k = lo + 1 := by omega
          subst k
          simpa using h
      · intro k hk
        exact down k (by omega)
      · intro i j hi hij hj
        exact mid i j (by omega) hij (by omega)
    · apply unimodal_of_steps lo up
      intro k hk
      by_cases hkr : k ≤ lo + ((width + 1 : ℕ) : ℤ)
      · have cmp := mid (lo + 1) k (by omega) (by omega) hkr
        have e : lo + 1 - 1 = lo := by omega
        rw [e] at cmp
        omega
      · exact down k (by omega)

/-- Every interval of ones preserves weak unimodality under convolution. -/
private theorem unimodal_window {a : ℤ → ℤ} (ha : Unimodal a) (r : ℕ) :
    Unimodal (window r a) := by
  obtain ⟨m, up, down⟩ := ha
  apply peak_of_middle m r
  · intro k hk
    have h := up (k - (r : ℤ)) k (by omega) hk
    have e := window_step r a k
    omega
  · intro k hk
    have h := down (k - (r : ℤ)) k (by omega) (by omega)
    have e := window_step r a k
    omega
  · intro i j hi hij hj
    rw [window_step, window_step]
    have h₁ := down i j (by omega) hij
    have h₂ := up (i - (r : ℤ)) (j - (r : ℤ)) (by omega) (by omega)
    omega

/-- A sequence supported on `[0,r]` becomes unimodal after a length-`r` window. -/
private theorem unimodal_first_window {a : ℤ → ℤ} (r : ℕ) (ha : ∀ k, 0 ≤ a k)
    (hzero : ∀ k, k < 0 ∨ (r : ℤ) < k → a k = 0) :
    Unimodal (window r a) := by
  have up (k : ℤ) (hk : k < (r : ℤ)) : window r a (k - 1) ≤ window r a k := by
    have e := window_step r a k
    rw [hzero (k - (r : ℤ)) (Or.inl (by omega))] at e
    have := ha k
    omega
  have down (k : ℤ) (hk : (r : ℤ) < k) : window r a k ≤ window r a (k - 1) := by
    have e := window_step r a k
    rw [hzero k (Or.inr hk)] at e
    have := ha (k - (r : ℤ))
    omega
  by_cases h : window r a ((r : ℤ) - 1) ≤ window r a r
  · apply unimodal_of_steps r _ down
    intro k hk
    rcases lt_or_eq_of_le hk with hk | rfl
    · exact up k hk
    · exact h
  · apply unimodal_of_steps ((r : ℤ) - 1) (fun k hk => up k (by omega))
    intro k hk
    by_cases hk' : (r : ℤ) < k
    · exact down k hk'
    · have e : k = (r : ℤ) := by omega
      rw [e]
      exact le_of_not_ge h

/-- The polynomial coefficient at a signed index, extended by zero to the left. -/
private def zcoeff (p : Polynomial ℤ) (k : ℤ) : ℤ :=
  if 0 ≤ k then p.coeff k.toNat else 0

@[simp] private theorem zcoeff_nat (p : Polynomial ℤ) (k : ℕ) :
    zcoeff p (k : ℤ) = p.coeff k := by
  simp [zcoeff]

/-- The (q)-integer of length `r`. -/
private noncomputable def qInteger (r : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Finset.range r, X ^ j

/-- The (q)-factorial, with its longest factor written first. -/
private noncomputable def qFactorial : ℕ → Polynomial ℤ
  | 0 => 1
  | r + 1 => qInteger (r + 1) * qFactorial r

/-- The delays are indexed by the number of rays to their right. After plucking
ray `i`, `i.succAbove` identifies the surviving rays in their original order. -/
noncomputable def starPlucking : (n : ℕ) → (Fin n → ℕ) → Polynomial ℤ
  | 0, _ => 1
  | n + 1, f =>
    ∑ i : Fin (n + 1),
      if f i = 1 then
        X ^ i.val * starPlucking n (fun j => max 1 (f (i.succAbove j) - 1))
      else 0

/-- The first-pluck polynomial, before multiplying by the contributions of
subsequent plucks. -/
private noncomputable def firstPluck {n : ℕ} (f : Fin n → ℕ) : Polynomial ℤ :=
  ∑ i : Fin n, if f i = 1 then X ^ i.val else 0

private theorem sum_X_pow_fin (n : ℕ) :
    (∑ i : Fin n, (X : Polynomial ℤ) ^ i.val) = qInteger n := by
  exact Fin.sum_univ_eq_sum_range (fun j : ℕ => (X : Polynomial ℤ) ^ j) n

private theorem starPlucking_all_one (n : ℕ) :
    starPlucking n (fun _ => 1) = qFactorial n := by
  induction n with
  | zero => rfl
  | succ n ih =>
    simp only [starPlucking, Nat.reduceSub, max_eq_left (by omega : 0 ≤ 1),
      ite_true, ih, qFactorial]
    rw [← Finset.sum_mul, sum_X_pow_fin]


/-- The specialization of the plucking recurrence to a star with delays 1 or 2. -/
private theorem starPlucking_factorization {n : ℕ} (f : Fin (n + 1) → ℕ)
    (hf : ∀ i, f i = 1 ∨ f i = 2) :
    starPlucking (n + 1) f = firstPluck f * qFactorial n := by
  have update (i : Fin (n + 1)) :
      (fun j : Fin n => max 1 (f (i.succAbove j) - 1)) = fun _ => 1 := by
    funext j
    rcases hf (i.succAbove j) with h | h <;> simp [h]
  simp only [starPlucking, update, starPlucking_all_one, firstPluck, Finset.sum_mul]
  apply Finset.sum_congr rfl
  intro i _
  split_ifs <;> simp

/-- The coefficients of the first-pluck polynomial are the eligibility indicators. -/
private theorem firstPluck_coeff {n : ℕ} (f : Fin n → ℕ) (k : ℕ) :
    (firstPluck f).coeff k = if h : k < n then (if f ⟨k, h⟩ = 1 then 1 else 0) else 0 := by
  rw [firstPluck, Polynomial.finsetSum_coeff]
  by_cases hk : k < n
  · rw [dite_eq_left hk, Finset.sum_eq_single (⟨k, hk⟩ : Fin n)]
    · split_ifs <;> simp
    · intro i _ hi
      have hki : k ≠ i.val := fun h => hi (Fin.ext h.symm)
      by_cases h : f i = 1 <;> simp [h, hki]
    · simp
  · rw [dite_eq_right hk]
    apply Finset.sum_eq_zero
    intro i _
    have hki : k ≠ i.val := by
      intro e
      exact hk (e.symm ▸ i.isLt)
    by_cases h : f i = 1 <;> simp [h, hki]

private theorem firstPluck_nonneg {n : ℕ} (f : Fin n → ℕ) (k : ℤ) :
    0 ≤ zcoeff (firstPluck f) k := by
  rw [zcoeff]
  split
  · rw [firstPluck_coeff]
    split
    · split <;> decide
    · decide
  · exact le_rfl

private theorem firstPluck_zero_outside {r : ℕ} (f : Fin (r + 1) → ℕ) (k : ℤ)
    (hk : k < 0 ∨ (r : ℤ) < k) : zcoeff (firstPluck f) k = 0 := by
  rcases hk with h | h
  · simp [zcoeff, not_le_of_gt h]
  · have hk' : 0 ≤ k := by omega
    have hkr : ¬ k.toNat < r + 1 := by omega
    simp [zcoeff, hk', firstPluck_coeff, hkr]

/-- Multiplication by a (q)-integer is exactly the sliding sum on coefficients. -/
private theorem zcoeff_mul_qInteger (p : Polynomial ℤ) (r : ℕ) :
    zcoeff (p * qInteger r) = window r (zcoeff p) := by
  funext k
  by_cases hk : 0 ≤ k
  · simp only [zcoeff, hk, ite_true, qInteger, Finset.mul_sum, Polynomial.finsetSum_coeff, window]
    apply Finset.sum_congr rfl
    intro j _
    rw [Polynomial.coeff_mul_X_pow']
    by_cases hj : j ≤ k.toNat
    · have hj' : 0 ≤ k - (j : ℤ) := by omega
      have e : (k - (j : ℤ)).toNat = k.toNat - j := by omega
      simp only [ite_eq_left hj, ite_eq_left hj', e]
    · have hj' : ¬ 0 ≤ k - (j : ℤ) := by omega
      simp only [ite_eq_right hj, ite_eq_right hj']
  · simp only [zcoeff, hk, ite_false, window]
    symm
    apply Finset.sum_eq_zero
    intro j _
    have hj : ¬ 0 ≤ k - (j : ℤ) := by omega
    exact ite_eq_right hj

private theorem unimodal_on_singleton {a : ℤ → ℤ} (h0 : 0 ≤ a 0)
    (hz : ∀ k, k ≠ 0 → a k = 0) : Unimodal a := by
  refine ⟨0, ?_, ?_⟩
  · intro i j hij hj
    by_cases hi : i = 0
    · have e : j = i := by omega
      rw [e]
    · rw [hz i hi]
      by_cases h : j = 0
      · simpa [h] using h0
      · rw [hz j h]
  · intro i j hi hij
    by_cases hj : j = 0
    · have e : j = i := by omega
      rw [e]
    · rw [hz j hj]
      by_cases h : i = 0
      · simpa [h] using h0
      · rw [hz i h]

private theorem unimodal_mul_qFactorial (r : ℕ) (p : Polynomial ℤ)
    (hp : Unimodal (zcoeff p)) : Unimodal (zcoeff (p * qFactorial r)) := by
  induction r generalizing p with
  | zero => simpa [qFactorial] using hp
  | succ r ih =>
    rw [qFactorial, ← mul_assoc]
    apply ih
    rw [zcoeff_mul_qInteger]
    exact unimodal_window hp (r + 1)

/-- Conjecture 4.1 for every ordered finite plane star with delays 1 or 2,
with the root-only star and zero polynomial included. -/
private theorem starPlucking_unimodal (n : ℕ) (f : Fin n → ℕ)
    (hf : ∀ i, f i = 1 ∨ f i = 2) :
    Unimodal (zcoeff (starPlucking n f)) := by
  cases n with
  | zero =>
    change Unimodal (zcoeff 1)
    refine unimodal_on_singleton ?_ ?_
    · simp [zcoeff]
    · intro k hk
      by_cases h : 0 ≤ k
      · have h' : k.toNat ≠ 0 := by omega
        simp [zcoeff, h, Polynomial.coeff_one, h']
      · simp [zcoeff, h]
  | succ r =>
    rw [starPlucking_factorization f hf]
    cases r with
    | zero =>
      rw [qFactorial, mul_one]
      apply unimodal_on_singleton (firstPluck_nonneg f 0)
      intro k hk
      apply firstPluck_zero_outside f k
      omega
    | succ r =>
      rw [qFactorial, ← mul_assoc]
      apply unimodal_mul_qFactorial
      rw [zcoeff_mul_qInteger]
      exact unimodal_first_window (r + 1) (firstPluck_nonneg f) (firstPluck_zero_outside f)

/-- The ordinary coefficient-index form of Conjecture 4.1. -/
theorem starPlucking_coeff_unimodal (n : ℕ) (f : Fin n → ℕ)
    (hf : ∀ i, f i = 1 ∨ f i = 2) :
    ∃ m : ℕ,
      (∀ i j : ℕ, i ≤ j → j ≤ m →
        (starPlucking n f).coeff i ≤ (starPlucking n f).coeff j) ∧
      (∀ i j : ℕ, m ≤ i → i ≤ j →
        (starPlucking n f).coeff j ≤ (starPlucking n f).coeff i) := by
  obtain ⟨m, up, down⟩ := starPlucking_unimodal n f hf
  refine ⟨m.toNat, ?_, ?_⟩
  · intro i j hij hj
    by_cases hm : 0 ≤ m
    · simpa using up (i : ℤ) (j : ℤ) (by omega) (by omega)
    · have e : i = j := by omega
      rw [e]
  · intro i j hi hij
    simpa using down (i : ℤ) (j : ℤ) (by omega) (by omega)

end D5.S3.Combinatorics.PluckingPolynomial.IbarraStarUnimodality
