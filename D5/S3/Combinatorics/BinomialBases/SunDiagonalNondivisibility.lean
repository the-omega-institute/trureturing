/- GID: D5/S3/Combinatorics/BinomialBases/SunDiagonalNondivisibility
   generality: G
   mirror-B: D5/B/S3/Combinatorics/BinomialBases/SunDiagonalNondivisibility
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: A positive witness for each diagonal binomial nondivisibility assertion. -/

import Mathlib.Algebra.BigOperators.Associated
import Mathlib.Algebra.BigOperators.Fin
import Mathlib.Algebra.BigOperators.Intervals
import Mathlib.Algebra.Order.BigOperators.GroupWithZero.Finset
import Mathlib.Data.Finset.Sort
import Mathlib.Data.Nat.Choose.Factorization
import Mathlib.FieldTheory.Finite.Basic
import Mathlib.Tactic.ByContra
import Mathlib.Tactic.Choose
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Zify
import Lean.Elab.Tactic.Omega

/-! The diagonal case of Sun's binomial nondivisibility conjecture. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset
open scoped BigOperators Nat

namespace D5.S3.Combinatorics.BinomialBases.SunDiagonalNondivisibility

/-- The positive-witness assertion in the remark following He–Yuan’s Theorem 1.9. -/
def claim : Prop :=
  ∀ k : ℕ, 3 ≤ k → ∃ n : ℕ, 0 < n ∧ ¬ ((k - 1) * n + 1) ∣ (k ^ 2 * n).choose (k * n)

private theorem card_primes_le {P : Finset ℕ} {k : ℕ}
    (hP : ∀ p ∈ P, Nat.Prime p ∧ p ≤ k + 1) : P.card ≤ k / 2 + 1 := by
  let index (p : ℕ) := if p = 2 then 0 else p / 2
  calc
    P.card ≤ (range (k / 2 + 1)).card := by
      apply card_le_card_of_injOn index
      · intro p hp
        have ⟨hpPrime, hpBound⟩ := hP p hp
        have hpOdd := hpPrime.eq_two_or_odd
        change index p ∈ range (k / 2 + 1)
        rw [mem_range]
        by_cases hp2 : p = 2
        · simp [index, hp2]
        · have hodd : p % 2 = 1 := hpOdd.resolve_left hp2
          simp only [index, ite_eq_right hp2]
          omega
      · intro p hp q hq heq
        have hpPrime := (hP p hp).1
        have hqPrime := (hP q hq).1
        have hpMin := hpPrime.two_le
        have hqMin := hqPrime.two_le
        rcases hpPrime.eq_two_or_odd with hp2 | hpOdd <;>
          rcases hqPrime.eq_two_or_odd with hq2 | hqOdd
        · omega
        · have hq2 : q ≠ 2 := by omega
          simp only [index, hp2, ite_eq_left rfl, ite_eq_right hq2] at heq
          omega
        · have hp2 : p ≠ 2 := by omega
          simp only [index, hq2, ite_eq_left rfl, ite_eq_right hp2] at heq
          omega
        · have hp2 : p ≠ 2 := by omega
          have hq2 : q ≠ 2 := by omega
          simp only [index, ite_eq_right hp2, ite_eq_right hq2] at heq
          omega
    _ = k / 2 + 1 := card_range _

/-- A common divisor coprime to the step of the progression divides the index difference. -/
private theorem dvd_index_sub {q a i j : ℕ} (hcop : q.Coprime a)
    (hi : q ∣ a * i + 1) (hj : q ∣ a * j + 1) : q ∣ j - i := by
  have h := Nat.dvd_sub hj hi
  rw [Nat.add_sub_add_right, ← Nat.mul_sub] at h
  exact hcop.dvd_of_dvd_mul_left h

private theorem sum_factorization_Ico (p n : ℕ) :
    (∑ t ∈ Ico 1 (n + 1), t.factorization p) = (n !).factorization p := by
  have h (t : ℕ) (ht : t ∈ Ico 1 (n + 1)) : t ≠ 0 :=
    Nat.ne_of_gt ((mem_Ico.mp ht).1 : 0 < t)
  rw [← Nat.factorization_prod_apply (p := p) (g := fun t => t) h, prod_Ico_id_eq_factorial]

/-- If `i` is a maximizing index for `p`, the valuation of the surviving product
is bounded by the valuation of the factorial of the full interval length minus one. -/
private theorem factorization_survivors_le {a k p i : ℕ} {R : Finset ℕ}
    (hp : p.Prime) (hcop : p.Coprime a) (hi : i ∈ Ico 1 (k + 2))
    (hR : R ⊆ Ico 1 (k + 2)) (hiR : i ∉ R)
    (hmax : ∀ t ∈ Ico 1 (k + 2), (a * t + 1).factorization p ≤
      (a * i + 1).factorization p) :
    (∏ t ∈ R, (a * t + 1)).factorization p ≤ (k !).factorization p := by
  have hiBounds := mem_Ico.mp hi
  have hpow (t : ℕ) (ht : t ∈ R) :
      p ^ (a * t + 1).factorization p ∣ a * t + 1 ∧
      p ^ (a * t + 1).factorization p ∣ a * i + 1 :=
    ⟨(hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero (a * t))).2 le_rfl,
      (hp.pow_dvd_iff_le_factorization (Nat.succ_ne_zero (a * i))).2 (hmax t (hR ht))⟩
  have hleft : (∑ t ∈ R with t < i, (a * t + 1).factorization p) ≤
      ((i - 1)!).factorization p := by
    have hsub : R.filter (fun t => t < i) ⊆ Ico 1 i := by
      intro t ht
      exact mem_Ico.mpr ⟨(mem_Ico.mp (hR (mem_filter.mp ht).1)).1, (mem_filter.mp ht).2⟩
    calc
      _ ≤ ∑ t ∈ R with t < i, (i - t).factorization p := by
        apply sum_le_sum
        intro t ht
        obtain ⟨htR, hti⟩ := mem_filter.mp ht
        obtain ⟨htPow, hiPow⟩ := hpow t htR
        exact (hp.pow_dvd_iff_le_factorization (Nat.sub_ne_zero_of_lt hti)).1
          (dvd_index_sub (Nat.Coprime.pow_left _ hcop) htPow hiPow)
      _ ≤ ∑ t ∈ Ico 1 i, (i - t).factorization p := sum_le_sum_of_subset hsub
      _ = ((i - 1)!).factorization p := by
        rw [sum_Ico_reflect (fun t : ℕ => t.factorization p) 1 (Nat.le_succ i)]
        rw [show i + 1 - i = 1 by omega, show i + 1 - 1 = i by omega]
        simpa only [Nat.sub_add_cancel hiBounds.1] using sum_factorization_Ico p (i - 1)
  have hright : (∑ t ∈ R with ¬t < i, (a * t + 1).factorization p) ≤
      ((k + 1 - i)!).factorization p := by
    have hsub : R.filter (fun t => ¬t < i) ⊆ Ico (i + 1) (k + 2) := by
      intro t ht
      obtain ⟨htR, hti⟩ := mem_filter.mp ht
      have htBounds := mem_Ico.mp (hR htR)
      have hne : t ≠ i := fun h => hiR (h ▸ htR)
      exact mem_Ico.mpr ⟨by omega, htBounds.2⟩
    calc
      _ ≤ ∑ t ∈ R with ¬t < i, (t - i).factorization p := by
        apply sum_le_sum
        intro t ht
        have hti := (mem_Ico.mp (hsub ht)).1
        obtain ⟨htPow, hiPow⟩ := hpow t (mem_filter.mp ht).1
        exact (hp.pow_dvd_iff_le_factorization (Nat.sub_ne_zero_of_lt (show i < t from hti))).1
          (dvd_index_sub (Nat.Coprime.pow_left _ hcop) hiPow htPow)
      _ ≤ ∑ t ∈ Ico (i + 1) (k + 2), (t - i).factorization p :=
        sum_le_sum_of_subset hsub
      _ = ((k + 1 - i)!).factorization p := by
        have hshift := sum_Ico_add_right_sub_eq (f := fun t : ℕ => t.factorization p)
          1 (k + 1 - i + 1) i
        rw [show 1 + i = i + 1 by omega, show k + 1 - i + 1 + i = k + 2 by omega] at hshift
        rw [hshift]
        exact sum_factorization_Ico p (k + 1 - i)
  have hfac : (i - 1)! * (k + 1 - i)! ∣ k ! := by
    have h := Nat.factorial_mul_factorial_dvd_factorial_add (i - 1) (k + 1 - i)
    rwa [show (i - 1) + (k + 1 - i) = k by omega] at h
  rw [Nat.factorization_prod_apply (g := fun t : ℕ => a * t + 1) (fun _ _ => by omega)]
  rw [← sum_filter_add_sum_filter_not R (fun t => t < i)
    (fun t => (a * t + 1).factorization p)]
  have hbound := Nat.add_le_add hleft hright
  refine hbound.trans ?_
  have hmul := Nat.factorization_mul (Nat.factorial_ne_zero (i - 1))
    (Nat.factorial_ne_zero (k + 1 - i))
  rw [← Pi.add_apply, ← Finsupp.coe_add, ← hmul]
  exact (Nat.factorization_le_iff_dvd
    (Nat.mul_ne_zero (Nat.factorial_ne_zero _) (Nat.factorial_ne_zero _))
    (Nat.factorial_ne_zero k)).2 hfac p

/-- Delete a maximizing index for each prime of the progression. The surviving
product divides `k!`, and at least `k+1` minus the number of primes survive. -/
private theorem exists_prime_deletion (a k : ℕ) :
    ∃ R : Finset ℕ, R ⊆ Ico 1 (k + 2) ∧
      k + 1 ≤ R.card + (∏ t ∈ Ico 1 (k + 2), (a * t + 1)).primeFactors.card ∧
      (∏ t ∈ R, (a * t + 1)) ∣ k ! := by
  classical
  let I := Ico 1 (k + 2)
  let x (t : ℕ) := a * t + 1
  let P := (I.prod x).primeFactors
  have hx (t : ℕ) : x t ≠ 0 := by simp [x]
  have hprod : I.prod x ≠ 0 := prod_ne_zero_iff.mpr fun t _ => hx t
  have hI : I.Nonempty := ⟨1, mem_Ico.mpr ⟨le_rfl, by omega⟩⟩
  have hmax (p : ℕ) :
      ∃ i ∈ I, ∀ t ∈ I, (x t).factorization p ≤ (x i).factorization p :=
    exists_max_image I (fun t => (x t).factorization p) hI
  choose index hindex hval using hmax
  let deleted := P.image index
  let R := I \ deleted
  have hdeleted : deleted ⊆ I := by
    intro i hi
    obtain ⟨p, _, rfl⟩ := mem_image.mp hi
    exact hindex p
  have hR : R ⊆ I := fun _ ht => (mem_sdiff.mp ht).1
  have hcard : R.card + deleted.card = I.card := card_sdiff_add_card_eq_card hdeleted
  have hPcard : deleted.card ≤ P.card := card_image_le
  have hIcard : I.card = k + 1 := by simp [I, Nat.card_Ico]
  refine ⟨R, hR, ?_, ?_⟩
  · change k + 1 ≤ R.card + P.card
    omega
  have hRprod : R.prod x ≠ 0 := prod_ne_zero_iff.mpr fun t _ => hx t
  apply (Nat.factorization_prime_le_iff_dvd hRprod (Nat.factorial_ne_zero k)).1
  intro p hp
  by_cases hpP : p ∈ P
  · have hpProd : p ∣ I.prod x := (Nat.mem_primeFactors.mp hpP).2.1
    obtain ⟨t, _, hpt⟩ := (hp.prime.dvd_finsetProd_iff x).mp hpProd
    have hcop : p.Coprime a := hp.coprime_iff_not_dvd.mpr fun ha =>
      hp.not_dvd_one ((Nat.dvd_add_iff_right (dvd_mul_of_dvd_left ha t)).mpr hpt)
    have hiR : index p ∉ R := fun hi =>
      (mem_sdiff.mp hi).2 (mem_image_of_mem index hpP)
    exact factorization_survivors_le hp hcop (hindex p) hR hiR (hval p)
  · have hnot : ¬p ∣ R.prod x := fun hd =>
      hpP (hp.mem_primeFactors (hd.trans (prod_dvd_prod_of_subset R I x hR)) hprod)
    simp [Nat.factorization_eq_zero_of_not_dvd hnot]

/-- The product of the first `r` entries is a lower bound for every product
of at least `r` entries at positive, distinct indices. -/
private theorem initial_product_le {a r : ℕ} {R : Finset ℕ}
    (hcard : r ≤ R.card) (hpos : ∀ t ∈ R, 1 ≤ t) :
    (∏ t ∈ Ico 1 (r + 1), (a * t + 1)) ≤ ∏ t ∈ R, (a * t + 1) := by
  let index := R.orderEmbOfCardLe hcard
  have hmem (i : Fin r) : index i ∈ R := R.orderEmbOfCardLe_mem hcard i
  have hindex (j : ℕ) (hj : j < r) : j + 1 ≤ index ⟨j, hj⟩ := by
    induction j with
    | zero => exact hpos _ (hmem ⟨0, hj⟩)
    | succ j ih =>
        have hj' : j < r := by omega
        have hlt : index ⟨j, hj'⟩ < index ⟨j + 1, hj⟩ :=
          index.strictMono (show (⟨j, hj'⟩ : Fin r) < ⟨j + 1, hj⟩ from Nat.lt_succ_self j)
        have hle := ih hj'
        omega
  calc
    _ = ∏ j : Fin r, (a * ((j : ℕ) + 1) + 1) := by
      rw [Fin.prod_univ_eq_prod_range (fun t : ℕ => a * (t + 1) + 1) r]
      rw [prod_Ico_eq_prod_range]
      simp only [Nat.add_sub_cancel, Nat.add_comm 1]
    _ ≤ _ := by
      apply prod_le_prod_of_injOn₀ (fun j : Fin r => index j)
      · exact index.injective.injOn
      · intro t ht
        obtain ⟨j, _, rfl⟩ := mem_image.mp ht
        exact hmem j
      · intro j _
        exact Nat.add_le_add_right (Nat.mul_le_mul_left a (hindex j.val j.isLt)) 1
      · intro j _
        exact Nat.zero_le _
      · intro t _ _
        omega

/-- Pair `t` with `k+1-t`. The reflected interval covers the entire
upper half of the factorial, and the comparison is strict at `t=2`. -/
private theorem factorial_lt_initial_product {k : ℕ} (hk : 3 ≤ k) :
    k ! < ∏ t ∈ Ico 1 ((k + 1) / 2 + 1), ((k - 1) * t + 1) := by
  let r := (k + 1) / 2
  change k ! < ∏ t ∈ Ico 1 (r + 1), ((k - 1) * t + 1)
  have hr2 : 2 ≤ r := by dsimp [r]; omega
  have hrk : r ≤ k := by dsimp [r]; omega
  have hcover : k + 1 - r ≤ r + 1 := by dsimp [r]; omega
  have hpair (t : ℕ) (ht : t ∈ Ico 1 (r + 1)) :
      t * (k + 1 - t) + (t - 1)^2 = (k - 1) * t + 1 := by
    have ht1 := (mem_Ico.mp ht).1
    have htTop : t ≤ k + 1 := by have := (mem_Ico.mp ht).2; omega
    have hk1 : 1 ≤ k := by omega
    zify [ht1, htTop, hk1]
    ring
  have hreflect :
      (∏ t ∈ Ico 1 (r + 1), (k + 1 - t)) = ∏ t ∈ Ico (k + 1 - r) (k + 1), t := by
    have h := prod_Ico_reflect (fun t : ℕ => t) 1
      (m := r + 1) (n := k + 1) (by omega)
    rwa [show k + 1 + 1 - (r + 1) = k + 1 - r by omega,
      show k + 1 + 1 - 1 = k + 1 by omega] at h
  have hupper : (∏ t ∈ Ico (r + 1) (k + 1), t) ≤
      ∏ t ∈ Ico (k + 1 - r) (k + 1), t := by
    apply prod_le_prod_of_subset_of_one_le₀
    · intro t ht
      obtain ⟨htlo, hthi⟩ := mem_Ico.mp ht
      exact mem_Ico.mpr ⟨hcover.trans htlo, hthi⟩
    · exact fun _ _ => Nat.zero_le _
    · intro t ht _
      have := (mem_Ico.mp ht).1
      omega
  calc
    k ! = (∏ t ∈ Ico 1 (r + 1), t) * ∏ t ∈ Ico (r + 1) (k + 1), t := by
      rw [prod_Ico_consecutive (fun t : ℕ => t) (Nat.succ_pos r) (Nat.succ_le_succ hrk),
        prod_Ico_id_eq_factorial]
    _ ≤ (∏ t ∈ Ico 1 (r + 1), t) * ∏ t ∈ Ico (k + 1 - r) (k + 1), t :=
      Nat.mul_le_mul_left _ hupper
    _ = ∏ t ∈ Ico 1 (r + 1), t * (k + 1 - t) := by rw [← hreflect, prod_mul_distrib]
    _ < _ := by
      apply prod_lt_prod₀
      · intro t ht
        obtain ⟨htlo, hthi⟩ := mem_Ico.mp ht
        exact Nat.mul_pos (by omega) (by omega)
      · intro t ht
        rw [← hpair t ht]
        exact Nat.le_add_right _ _
      · have ht : 2 ∈ Ico 1 (r + 1) := mem_Ico.mpr ⟨by omega, by omega⟩
        refine ⟨2, ht, ?_⟩
        rw [← hpair 2 ht]
        exact Nat.lt_succ_self _

/-- The progression contains a term at index at most `k` with a prime divisor above `k+1`. -/
private theorem exists_large_prime_divisor {k : ℕ} (hk : 3 ≤ k) :
    ∃ p t : ℕ, p.Prime ∧ k + 1 < p ∧ 1 ≤ t ∧ t ≤ k ∧ p ∣ (k - 1) * t + 1 := by
  let I := Ico 1 (k + 2)
  let x (t : ℕ) := (k - 1) * t + 1
  let P := (I.prod x).primeFactors
  have hlarge : ∃ p ∈ P, k + 1 < p := by
    by_contra! hsmall
    have hP : P.card ≤ k / 2 + 1 :=
      card_primes_le (fun p hp => ⟨Nat.prime_of_mem_primeFactors hp, hsmall p hp⟩)
    obtain ⟨R, hR, hcard, hdvd⟩ := exists_prime_deletion (k - 1) k
    change k + 1 ≤ R.card + P.card at hcard
    have hRcard : (k + 1) / 2 ≤ R.card := by omega
    have hpos (t : ℕ) (ht : t ∈ R) : 1 ≤ t := (mem_Ico.mp (hR ht)).1
    have hle := (factorial_lt_initial_product hk).trans_le
      (initial_product_le (a := k - 1) hRcard hpos)
    exact (not_lt_of_ge (Nat.le_of_dvd (Nat.factorial_pos k) hdvd)) hle
  obtain ⟨p, hpP, hpLarge⟩ := hlarge
  obtain ⟨hp, hpProd, _⟩ := Nat.mem_primeFactors.mp hpP
  obtain ⟨t, ht, hpt⟩ := (hp.prime.dvd_finsetProd_iff x).mp hpProd
  obtain ⟨ht1, ht2⟩ := mem_Ico.mp ht
  refine ⟨p, t, hp, hpLarge, ht1, ?_, hpt⟩
  by_contra! htk
  have htEq : t = k + 1 := by omega
  have hxEq : x t = k ^ 2 := by
    dsimp [x]
    rw [htEq]
    have hk1 : 1 ≤ k := by omega
    zify [hk1]
    ring
  have hpPow : p ∣ k ^ 2 := by rwa [← hxEq]
  have hpk := hp.dvd_of_dvd_pow hpPow
  have := Nat.le_of_dvd (show 0 < k by omega) hpk
  omega

private theorem diagonal_split {k n : ℕ} (hk : 1 ≤ k) :
    k * ((k - 1) * n) + k * n = k ^ 2 * n := by
  zify [hk]
  ring

private theorem large_prime_coprime {k p : ℕ} (hk : 3 ≤ k) (hp : p.Prime)
    (hlarge : k + 1 < p) : p.Coprime (k - 1) := by
  exact Nat.coprime_of_lt_prime (by omega) (by omega) hp

/-- A prime power in the denominator contributes at most `e-1` carries
when the same prime divides a progression term at index `1 ≤ t ≤ k`. -/
private theorem factorization_choose_le_of_prime_power {k p t e n : ℕ}
    (hk : 3 ≤ k) (hp : p.Prime) (hlarge : k + 1 < p)
    (ht1 : 1 ≤ t) (htk : t ≤ k) (htdvd : p ∣ (k - 1) * t + 1)
    (he : 0 < e) (hn : (k - 1) * n + 1 = p ^ e) :
    ((k ^ 2 * n).choose (k * n)).factorization p ≤ e - 1 := by
  have hkp : k < p := by omega
  have hk1 : 1 ≤ k := by omega
  have hndvd : p ∣ (k - 1) * n + 1 := by
    rw [hn]
    exact dvd_pow_self p (Nat.ne_of_gt he)
  have hnt : n ≡ t [MOD p] :=
    Nat.ModEq.cancel_left_of_coprime (large_prime_coprime hk hp hlarge)
      (Nat.ModEq.add_right_cancel' 1 (hndvd.modEq_zero_nat.trans htdvd.zero_modEq_nat))
  have hkt : k * t ≡ t - 1 [MOD p] := by
    apply Nat.ModEq.add_right_cancel' 1
    calc
      k * t + 1 = (k - 1) * t + 1 + t := by
        zify [hk1]
        ring
      _ ≡ t [MOD p] := by simpa only [zero_add] using htdvd.modEq_zero_nat.add_right t
      _ = (t - 1) + 1 := (Nat.sub_add_cancel ht1).symm
  have hlow : (k * n) % p = t - 1 :=
    Nat.mod_eq_of_modEq ((hnt.mul_left k).trans hkt) (by omega)
  have hother : k * ((k - 1) * n) ≡ p - k [MOD p] := by
    apply Nat.ModEq.add_right_cancel' k
    calc
      k * ((k - 1) * n) + k = k * ((k - 1) * n + 1) := by ring
      _ ≡ 0 [MOD p] := by simpa only [mul_zero] using hndvd.modEq_zero_nat.mul_left k
      _ ≡ p [MOD p] := (dvd_refl p).zero_modEq_nat
      _ = (p - k) + k := (Nat.sub_add_cancel hkp.le).symm
  have hhigh : (k * ((k - 1) * n)) % p = p - k :=
    Nat.mod_eq_of_modEq hother (by omega)
  have hfirst : (k * n) % p + (k * ((k - 1) * n)) % p < p := by
    rw [hlow, hhigh]
    omega
  have hcoeff : k ^ 2 ≤ (k - 1) * p := calc
    k ^ 2 ≤ k ^ 2 + (k - 2) := Nat.le_add_right _ _
    _ = (k - 1) * (k + 2) := by
      have hk2 : 2 ≤ k := by omega
      zify [hk1, hk2]
      ring
    _ ≤ (k - 1) * p := Nat.mul_le_mul_left _ (by omega)
  have hsize : k ^ 2 * n < p ^ (e + 1) := calc
    k ^ 2 * n ≤ ((k - 1) * p) * n := Nat.mul_le_mul_right n hcoeff
    _ = p * ((k - 1) * n) := by ring
    _ < p * p ^ e := Nat.mul_lt_mul_of_pos_left (by omega) hp.pos
    _ = p ^ (e + 1) := by rw [pow_succ, mul_comm]
  have hsplit := diagonal_split (n := n) hk1
  have hlog : Nat.log p (k * ((k - 1) * n) + k * n) < e + 1 := by
    rw [hsplit]
    exact Nat.log_lt_of_lt_pow' (Nat.succ_ne_zero e) hsize
  rw [← hsplit, Nat.factorization_choose' hp hlog]
  calc
    _ ≤ (Ico 2 (e + 1)).card := by
      apply card_le_card
      intro j hj
      obtain ⟨hjRange, hjCarry⟩ := mem_filter.mp hj
      obtain ⟨hj1, hjTop⟩ := mem_Ico.mp hjRange
      refine mem_Ico.mpr ⟨?_, hjTop⟩
      by_contra! hj2
      have hjEq : j = 1 := by omega
      subst j
      exact (not_le_of_gt hfirst) (by simpa only [pow_one] using hjCarry)
    _ = e - 1 := by rw [Nat.card_Ico]; omega

/-- Euler's theorem gives a positive witness for every positive multiple of
the totient exponent, with an explicit bound on the binomial valuation. -/
private theorem prime_power_witness_of_totient_dvd {k p t e : ℕ}
    (hk : 3 ≤ k) (hp : p.Prime) (hlarge : k + 1 < p)
    (ht1 : 1 ≤ t) (htk : t ≤ k) (htdvd : p ∣ (k - 1) * t + 1)
    (he : 0 < e) (hmultiple : (k - 1).totient ∣ e) :
    let n := (p ^ e - 1) / (k - 1)
    0 < n ∧ (k - 1) * n + 1 = p ^ e ∧
      ((k ^ 2 * n).choose (k * n)).factorization p ≤ e - 1 ∧
      ¬ ((k - 1) * n + 1) ∣ (k ^ 2 * n).choose (k * n) := by
  let n := (p ^ e - 1) / (k - 1)
  change 0 < n ∧ (k - 1) * n + 1 = p ^ e ∧
    ((k ^ 2 * n).choose (k * n)).factorization p ≤ e - 1 ∧
    ¬ ((k - 1) * n + 1) ∣ (k ^ 2 * n).choose (k * n)
  have hEuler := Nat.ModEq.pow_totient (large_prime_coprime hk hp hlarge)
  have hcongr : p ^ e ≡ 1 [MOD k - 1] := by
    obtain ⟨m, hm⟩ := hmultiple
    simpa only [hm, pow_mul, one_pow] using hEuler.pow m
  have hdiv : k - 1 ∣ p ^ e - 1 := hcongr.symm.dvd'
  have hmul : (k - 1) * n = p ^ e - 1 := by
    rw [mul_comm]
    exact Nat.div_mul_cancel hdiv
  have hpow : 1 < p ^ e := Nat.one_lt_pow (by omega : e ≠ 0) hp.one_lt
  have hn : (k - 1) * n + 1 = p ^ e := by omega
  have hnPos : 0 < n := by
    apply Nat.pos_of_ne_zero
    intro hnZero
    rw [hnZero, mul_zero, zero_add] at hn
    exact (ne_of_gt hpow) hn.symm
  have hval := factorization_choose_le_of_prime_power hk hp hlarge ht1 htk htdvd he hn
  have hle : k * n ≤ k ^ 2 * n := by
    rw [← diagonal_split (by omega : 1 ≤ k)]
    exact Nat.le_add_left _ _
  refine ⟨hnPos, hn, hval, ?_⟩
  rw [hn, hp.pow_dvd_iff_le_factorization (Nat.choose_ne_zero hle)]
  omega

/-- For each `k` the same prime gives witnesses at all positive totient multiples. -/
private theorem sun_diagonal_prime_power_family {k : ℕ} (hk : 3 ≤ k) :
    ∃ p : ℕ, p.Prime ∧ k + 1 < p ∧ p ≤ (k - 1) * k + 1 ∧
      ∀ e : ℕ, 0 < e → (k - 1).totient ∣ e →
        let n := (p ^ e - 1) / (k - 1)
        0 < n ∧ (k - 1) * n + 1 = p ^ e ∧
          ((k ^ 2 * n).choose (k * n)).factorization p ≤ e - 1 ∧
          ¬ ((k - 1) * n + 1) ∣ (k ^ 2 * n).choose (k * n) := by
  obtain ⟨p, t, hp, hlarge, ht1, htk, htdvd⟩ := exists_large_prime_divisor hk
  have hpUpper : p ≤ (k - 1) * k + 1 :=
    (Nat.le_of_dvd (by omega) htdvd).trans
      (Nat.add_le_add_right (Nat.mul_le_mul_left (k - 1) htk) 1)
  exact ⟨p, hp, hlarge, hpUpper, fun _ he hm =>
    prime_power_witness_of_totient_dvd hk hp hlarge ht1 htk htdvd he hm⟩

/-- For every `k ≥ 3`, the diagonal binomial coefficient has a positive nondivisibility witness. -/
theorem result : claim := by
  intro k hk
  obtain ⟨p, _, _, _, witness⟩ := sun_diagonal_prime_power_family hk
  have htot : 0 < (k - 1).totient := Nat.totient_pos.mpr (by omega)
  obtain ⟨hn, _, _, hndvd⟩ := witness (k - 1).totient htot dvd_rfl
  exact ⟨(p ^ (k - 1).totient - 1) / (k - 1), hn, hndvd⟩

end D5.S3.Combinatorics.BinomialBases.SunDiagonalNondivisibility
