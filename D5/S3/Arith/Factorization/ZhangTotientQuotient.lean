/- GID: D5/S3/Arith/Factorization/ZhangTotientQuotient
   generality: G
   mirror-B: D5/B/S3/Arith/Factorization/ZhangTotientQuotient
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Nat.Totient]
   utility: none
   digest: Positive rationals are quotients of cubed and fifth-powered totients of squares. -/

import D5.S3.Weil.PrimeNumberTheorem.DyadicProgressionPrimes
import Mathlib.Data.Nat.Totient
import Mathlib.NumberTheory.PrimesCongruentOne
import Mathlib.Data.Nat.GCD.BigOperators
import Mathlib.Data.Rat.Cast.Order
import Mathlib.Tactic
import Mathlib.Data.Nat.ChineseRemainder
import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Finset.SymmDiff

/-!
Omega original.
Zhang–Chen–Li–Yuan Question 3.1 follows from predecessor-closed prime support
completion. The denominator support can be contained in the numerator support.
-/

namespace D5.S3.Arith.Factorization.ZhangTotientQuotient

open scoped BigOperators

private def PrimeSet (S : Finset ℕ) : Prop := ∀ p ∈ S, Nat.Prime p

private def predecessorProduct (S : Finset ℕ) : ℕ := ∏ r ∈ S, (r - 1)

private def predecessorVal (S : Finset ℕ) (p : ℕ) : ℕ :=
  (predecessorProduct S).factorization p

private def indicator (S : Finset ℕ) (p : ℕ) : ℤ := if p ∈ S then 1 else 0

private def ParitySupport (e : ℕ → ℤ) (S : Finset ℕ) : Prop :=
  PrimeSet S ∧ ∀ p, p.Prime → (indicator S p + predecessorVal S p) % 2 = e p % 2

private theorem predecessorProduct_ne_zero {S : Finset ℕ} (hS : PrimeSet S) :
    predecessorProduct S ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun p hp => by have := (hS p hp).two_le; omega

private theorem predecessorVal_eq_sum {S : Finset ℕ} (hS : PrimeSet S) (p : ℕ) :
    predecessorVal S p = ∑ r ∈ S, (r - 1).factorization p :=
  Nat.factorization_prod_apply fun r hr => by have := (hS r hr).two_le; omega

private theorem predecessorVal_union {S T : Finset ℕ} (hS : PrimeSet S) (hT : PrimeSet T)
    (hST : Disjoint S T) (p : ℕ) :
    predecessorVal (S ∪ T) p = predecessorVal S p + predecessorVal T p := by
  rw [predecessorVal_eq_sum (fun r hr => (Finset.mem_union.mp hr).elim (hS r) (hT r)),
    predecessorVal_eq_sum hS, predecessorVal_eq_sum hT, Finset.sum_union hST]

private theorem predecessorVal_eq_zero_of_le {S : Finset ℕ} (hS : PrimeSet S) {p : ℕ}
    (hp : ∀ r ∈ S, r ≤ p) : predecessorVal S p = 0 := by
  rw [predecessorVal_eq_sum hS]
  exact Finset.sum_eq_zero fun r hr => Nat.factorization_eq_zero_of_lt (by
    have := (hS r hr).two_le
    have := hp r hr
    omega)

private theorem paritySupport_exists_bounded (N : ℕ) (e : ℕ → ℤ)
    (he : ∀ p, p.Prime → N < p → e p = 0) :
    ∃ S, ParitySupport e S ∧ ∀ p ∈ S, p ≤ N := by
  induction N generalizing e with
  | zero =>
    refine ⟨∅, ⟨by simp [PrimeSet], ?_⟩, by simp⟩
    intro p hp
    simp [indicator, predecessorVal, predecessorProduct, he p hp hp.pos]
  | succ N ih =>
    let k := N + 1
    by_cases hk : k.Prime ∧ e k % 2 = 1
    · let f : ℕ → ℤ := fun p => if p = k then 0 else e p - (k - 1 : ℕ).factorization p
      have hf : ∀ p, p.Prime → N < p → f p = 0 := by
        intro p hp hpN
        by_cases heq : p = k
        · simp [f, heq]
        · have hlt : k < p := by dsimp [k] at *; omega
          simp [f, heq, he p hp hlt, Nat.factorization_eq_zero_of_lt (show k - 1 < p by omega)]
      obtain ⟨S, ⟨hS, hpar⟩, hbound⟩ := ih f hf
      have hkS : k ∉ S := fun h => by have := hbound k h; dsimp [k] at this; omega
      have hsingle : PrimeSet {k} := by simpa [PrimeSet] using hk.1
      have hd : Disjoint ({k} : Finset ℕ) S := by simpa using hkS
      refine ⟨{k} ∪ S, ⟨fun p hp => (Finset.mem_union.mp hp).elim (hsingle p) (hS p), ?_⟩, ?_⟩
      · intro p hp
        rw [predecessorVal_union hsingle hS hd, predecessorVal_eq_sum hsingle]
        simp only [Finset.sum_singleton, Nat.cast_add]
        by_cases heq : p = k
        · subst p
          have hz : predecessorVal S k = 0 :=
            predecessorVal_eq_zero_of_le hS (fun r hr => (hbound r hr).trans (Nat.le_succ N))
          simp [indicator, hk.2, hz,
            Nat.factorization_eq_zero_of_lt (show k - 1 < k by dsimp [k]; omega)]
        · have h := hpar p hp
          simp [f, heq] at h
          simp only [indicator, Finset.mem_union, Finset.mem_singleton, heq, false_or] at h ⊢
          omega
      · intro p hp
        rcases Finset.mem_union.mp hp with hp | hp
        · exact (Finset.mem_singleton.mp hp).le
        · exact (hbound p hp).trans (Nat.le_succ N)
    · let f : ℕ → ℤ := fun p => if p = k then 0 else e p
      have hf : ∀ p, p.Prime → N < p → f p = 0 := by
        intro p hp hpN
        by_cases heq : p = k
        · simp [f, heq]
        · have hlt : k < p := by dsimp [k] at *; omega
          simp [f, heq, he p hp hlt]
      obtain ⟨S, ⟨hS, hpar⟩, hbound⟩ := ih f hf
      refine ⟨S, ⟨hS, ?_⟩, fun p hp => (hbound p hp).trans (Nat.le_succ N)⟩
      intro p hp
      have h := hpar p hp
      by_cases heq : p = k
      · subst p
        have hk0 : e k % 2 = 0 := by
          have hcases : e k % 2 = 0 ∨ e k % 2 = 1 := by omega
          exact hcases.resolve_right fun h => hk ⟨hp, h⟩
        simpa [f, hk0] using h
      · simpa [f, heq] using h

private theorem exists_paritySupport {e : ℕ → ℤ}
    (he : ∃ N : ℕ, ∀ p, p.Prime → N < p → e p = 0) :
    ∃ S, ParitySupport e S := by
  obtain ⟨N, hN⟩ := he
  obtain ⟨S, hS, _⟩ := paritySupport_exists_bounded N e hN
  exact ⟨S, hS⟩

/-- Primes in the same open dyadic interval have all predecessor factors below its cutoff. -/
private theorem prime_dvd_predecessor_lt_of_lt_two_mul {L r p : ℕ} (hL : 3 ≤ L)
    (hr : r.Prime) (hrL : L < r) (hrU : r < 2 * L)
    (hp : p.Prime) (hd : p ∣ r - 1) : p < L := by
  have heven : 2 ∣ r - 1 := by
    obtain ⟨j, hj⟩ := hr.odd_of_ne_two (by omega)
    exact ⟨j, by omega⟩
  by_cases hp2 : p = 2
  · omega
  · have hco : Nat.Coprime p 2 := hp.coprime_iff_not_dvd.mpr
      fun h => hp2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp h)
    have hl := Nat.le_of_dvd (show 0 < r - 1 by omega) (hco.mul_dvd_of_dvd_of_dvd hd heven)
    omega

private theorem exclusive_exponent (d : ℤ) (h3 : d % 3 = 0) (h2 : d % 2 = 1) (hmin : 3 ≤ d) :
    ∃ u : ℕ, 0 < u ∧ 3 * (2 * (u : ℤ) - 1) = d := by
  let u := (d + 3) / 6
  have hu : 0 < u := by dsimp [u]; omega
  refine ⟨u.toNat, by omega, ?_⟩
  rw [Int.toNat_of_nonneg hu.le]
  dsimp [u]
  omega

private theorem common_exponents (d : ℤ) (h2 : d % 2 = 0) :
    ∃ u w : ℕ, 0 < u ∧ 0 < w ∧ 6 * (u : ℤ) - 10 * (w : ℤ) + 2 = d := by
  let z := (d - 2) / 2
  let t := 1 + 2 * (z.natAbs : ℤ)
  let u := 2 * z + 5 * t
  let w := z + 3 * t
  have hu : 0 < u := by dsimp [u, t]; omega
  have hw : 0 < w := by dsimp [w, t]; omega
  refine ⟨u.toNat, w.toNat, by omega, by omega, ?_⟩
  rw [Int.toNat_of_nonneg hu.le, Int.toNat_of_nonneg hw.le]
  dsimp [u, w, z]
  omega

/-- The prime-distribution input. A finite set of reduced classes for one modulus has
two distinct primes per class at arbitrarily large common open dyadic cutoffs. -/
private def IntervalPrimes : Prop :=
  ∀ M : ℕ, 3 ≤ M → ∀ classes : Finset ℕ, (∀ c ∈ classes, c.Coprime M) →
    ∀ L₀ : ℕ, ∃ L ≥ L₀, ∀ c ∈ classes, ∃ r s : ℕ, r ≠ s ∧
      r.Prime ∧ L < r ∧ r < 2 * L ∧ r ≡ c [MOD M] ∧
      s.Prime ∧ L < s ∧ s < 2 * L ∧ s ≡ c [MOD M]

private def smallCommon (T : Finset ℕ) (L : ℕ) : Finset ℕ :=
  (Finset.range (L + 1)).filter fun r => r.Prime ∧ r ∉ T

private theorem mem_smallCommon {T : Finset ℕ} {L r : ℕ} :
    r ∈ smallCommon T L ↔ r ≤ L ∧ r.Prime ∧ r ∉ T := by
  simp [smallCommon]

private theorem smallCommon_prime (T : Finset ℕ) (L : ℕ) : PrimeSet (smallCommon T L) :=
  fun _ hr => (mem_smallCommon.mp hr).2.1

private theorem predecessorVal_mono {S U : Finset ℕ} (hU : PrimeSet U) (hSU : S ⊆ U) (p : ℕ) :
    predecessorVal S p ≤ predecessorVal U p := by
  rw [predecessorVal_eq_sum (fun _ h => hU _ (hSU h)), predecessorVal_eq_sum hU]
  exact Finset.sum_le_sum_of_subset hSU

private theorem smallCommon_mono (T : Finset ℕ) {L L' : ℕ} (h : L ≤ L') :
    smallCommon T L ⊆ smallCommon T L' := by
  intro r hr
  obtain ⟨hrL, hprime, hrT⟩ := mem_smallCommon.mp hr
  exact mem_smallCommon.mpr ⟨hrL.trans h, hprime, hrT⟩

private theorem exists_le_predecessorVal_smallCommon (T : Finset ℕ) {p : ℕ} (hp : p.Prime) (b : ℕ) :
    ∃ L, b ≤ predecessorVal (smallCommon T L) p := by
  induction b with
  | zero => exact ⟨0, Nat.zero_le _⟩
  | succ b ih =>
    obtain ⟨L, hL⟩ := ih
    obtain ⟨r, hr, hgt, hmod⟩ := Nat.exists_prime_gt_modEq_one (max L (T.sup id)) hp.ne_zero
    have hrL : L < r := (le_max_left _ _).trans_lt hgt
    have hrT : r ∉ T := fun h =>
      (not_le_of_gt ((le_max_right _ _).trans_lt hgt)) (Finset.le_sup (f := id) h)
    have hrnot : r ∉ smallCommon T L := fun h => (not_le_of_gt hrL) (mem_smallCommon.mp h).1
    have hsub : insert r (smallCommon T L) ⊆ smallCommon T r := by
      intro s hs
      rcases Finset.mem_insert.mp hs with rfl | hs
      · exact mem_smallCommon.mpr ⟨le_rfl, hr, hrT⟩
      · exact smallCommon_mono T hrL.le hs
    have hinc := predecessorVal_mono (smallCommon_prime T r) hsub p
    rw [predecessorVal_eq_sum (fun s hs => smallCommon_prime T r s (hsub hs)),
      Finset.sum_insert hrnot, ← predecessorVal_eq_sum (smallCommon_prime T L)] at hinc
    have hval : 1 ≤ (r - 1).factorization p := by
      rw [← hp.pow_dvd_iff_le_factorization (show r - 1 ≠ 0 by have := hr.two_le; omega), pow_one]
      exact hmod.symm.dvd'
    exact ⟨r, by omega⟩

private theorem exists_common_lower_bound {T : Finset ℕ} (hT : PrimeSet T) (b : ℕ → ℕ) :
    ∃ L, ∀ p ∈ T, b p ≤ predecessorVal (smallCommon T L) p := by
  choose L hL using fun p : T => exists_le_predecessorVal_smallCommon T (hT p p.property) (b p)
  refine ⟨T.attach.sup L, fun p hp => (hL ⟨p, hp⟩).trans ?_⟩
  exact predecessorVal_mono (smallCommon_prime T _) (smallCommon_mono T
    (Finset.le_sup (f := L) (Finset.mem_attach T ⟨p, hp⟩))) p

private def modulusExponent (p : ℕ) : ℕ := if p = 2 then 4 else 2

private def coordinateModulus (p : ℕ) : ℕ := p ^ modulusExponent p

private def coordinateResidue (target p : ℕ) : ℕ :=
  if p = 2 then (if target = 2 then 3 else 9)
  else (if p = target then 1 + p else 2)

private theorem coordinate_reduced {p : ℕ} (hp : p.Prime) (target : ℕ) :
    ¬ p ∣ coordinateResidue target p := by
  by_cases h2 : p = 2
  · subst p
    by_cases ht : target = 2 <;> norm_num [coordinateResidue, ht]
  · by_cases ht : p = target
    · rw [coordinateResidue, ite_eq_right h2, ite_eq_left ht]
      intro hd
      apply hp.not_dvd_one
      simpa using Nat.dvd_sub hd (dvd_refl p)
    · rw [coordinateResidue, ite_eq_right h2, ite_eq_right ht]
      exact fun hd => h2 ((Nat.prime_dvd_prime_iff_eq hp Nat.prime_two).mp hd)

private theorem valuation_of_modEq {p a r k m : ℕ} (hp : p.Prime)
    (hr : 2 ≤ r) (ha : 1 ≤ a) (hkm : k + 1 ≤ m) (hmod : r ≡ a [MOD p ^ m])
    (hd : p ^ k ∣ a - 1) (hnd : ¬ p ^ (k + 1) ∣ a - 1) :
    (r - 1).factorization p = k := by
  have hsub := hmod.sub (show 1 ≤ r by omega) ha (Nat.ModEq.refl 1)
  have transfer {i : ℕ} (hi : i ≤ m) : p ^ i ∣ r - 1 ↔ p ^ i ∣ a - 1 := by
    have h := hsub.of_dvd (pow_dvd_pow p hi)
    constructor
    · intro hdvd
      exact Nat.modEq_zero_iff_dvd.mp (h.symm.trans hdvd.modEq_zero_nat)
    · intro hdvd
      exact Nat.modEq_zero_iff_dvd.mp (h.trans hdvd.modEq_zero_nat)
  have hpiff := fun i => hp.pow_dvd_iff_le_factorization (k := i) (show r - 1 ≠ 0 by omega)
  have hlow := (hpiff k).mp ((transfer (show k ≤ m by omega)).mpr hd)
  have hhigh := mt (hpiff (k + 1)).mpr (mt (transfer hkm).mp hnd)
  omega

/-- For odd coordinates the exact values are 0 and 1. At 2 they are 3 and 1. -/
private theorem coordinate_valuation {p r : ℕ} (hp : p.Prime) (hr : 2 ≤ r)
    (target : ℕ) (hmod : r ≡ coordinateResidue target p [MOD coordinateModulus p]) :
    (r - 1).factorization p % 3 = if p = target then 1 else 0 := by
  by_cases h2 : p = 2
  · subst p
    by_cases ht : target = 2
    · have hv : (r - 1).factorization 2 = 1 := by
        apply valuation_of_modEq Nat.prime_two hr (a := 3) (m := 4)
        · decide
        · decide
        · simpa [coordinateModulus, modulusExponent, coordinateResidue, ht] using hmod
        · decide
        · decide
      simp [hv, ht]
    · have hv : (r - 1).factorization 2 = 3 := by
        apply valuation_of_modEq Nat.prime_two hr (a := 9) (m := 4)
        · decide
        · decide
        · simpa [coordinateModulus, modulusExponent, coordinateResidue, ht] using hmod
        · decide
        · decide
      simp [hv, Ne.symm ht]
  · by_cases ht : p = target
    · subst target
      have hv : (r - 1).factorization p = 1 := by
        apply valuation_of_modEq hp hr (a := 1 + p) (m := 2)
        · omega
        · decide
        · simpa [coordinateModulus, modulusExponent, coordinateResidue, h2] using hmod
        · simp
        · simp only [Nat.add_sub_cancel_left]
          intro hd
          have hle := Nat.le_of_dvd hp.pos hd
          have hp2 := hp.two_le
          have hmul := Nat.mul_le_mul_right p hp2
          rw [pow_two] at hle
          omega
      simp [hv]
    · have hv : (r - 1).factorization p = 0 := by
        apply valuation_of_modEq hp hr (a := 2) (m := 2)
        · decide
        · decide
        · simpa [coordinateModulus, modulusExponent, coordinateResidue, h2, ht] using hmod
        · simp
        · simpa using hp.not_dvd_one
      simp [hv, ht]

private theorem exists_unit_predecessor_classes (T : Finset ℕ) (hT : PrimeSet T) :
    ∃ M : ℕ, 3 ≤ M ∧ ∃ c : ℕ → ℕ, ∀ t ∈ T, (c t).Coprime M ∧
      ∀ r : ℕ, 2 ≤ r → r ≡ c t [MOD M] → ∀ p ∈ T,
        (r - 1).factorization p % 3 = if p = t then 1 else 0 := by
  let U := insert 2 T
  have hU : PrimeSet U := fun p hp => by
    rcases Finset.mem_insert.mp hp with rfl | hp
    · exact Nat.prime_two
    · exact hT p hp
  let M := ∏ p ∈ U, coordinateModulus p
  have hdvd p (hp : p ∈ U) : coordinateModulus p ∣ M := Finset.dvd_prod_of_mem _ hp
  have hnz p (hp : p ∈ U) : coordinateModulus p ≠ 0 :=
    pow_ne_zero _ (hU p hp).ne_zero
  have hM : 0 < M := Nat.pos_of_ne_zero (Finset.prod_ne_zero_iff.mpr hnz)
  have hM3 : 3 ≤ M := by
    have h16 : 16 ≤ M := Nat.le_of_dvd hM (by
      simpa [coordinateModulus, modulusExponent] using hdvd 2 (Finset.mem_insert_self 2 T))
    omega
  have hpair : Set.Pairwise (↑U : Set ℕ) (fun p q => (coordinateModulus p).Coprime (coordinateModulus q)) :=
    fun p hp q hq hpq => Nat.coprime_pow_primes _ _ (hU p hp) (hU q hq) hpq
  let c (t : ℕ) := Nat.chineseRemainderOfFinset (coordinateResidue t) coordinateModulus U hnz hpair
  refine ⟨M, hM3, fun t => c t, fun t _ => ⟨?_, ?_⟩⟩
  · apply Nat.coprime_prod_right_iff.mpr
    intro p hp
    apply (hU p hp).coprime_pow_of_not_dvd
    intro h
    have hpmod : p ∣ coordinateModulus p := by
      exact dvd_pow_self _ (by unfold modulusExponent; split <;> decide)
    exact coordinate_reduced (hU p hp) t (Nat.modEq_zero_iff_dvd.mp
      (((c t).property p hp).of_dvd hpmod |>.symm.trans h.modEq_zero_nat))
  · intro r hr hmod p hp
    have hpU : p ∈ U := Finset.mem_insert.mpr (Or.inr hp)
    exact coordinate_valuation (hT p hp) hr t
      ((hmod.of_dvd (hdvd p hpU)).trans ((c t).property p hpU))


private theorem exists_corrections (hInterval : IntervalPrimes) {T : Finset ℕ}
    (hT : PrimeSet T) (L₀ : ℕ) :
    ∃ L ≥ L₀, ∀ t ∈ T, ∃ r s : ℕ, r ≠ s ∧
      r.Prime ∧ L < r ∧ r < 2 * L ∧
      s.Prime ∧ L < s ∧ s < 2 * L ∧
      ∀ p ∈ T, (r - 1).factorization p % 3 = (if p = t then 1 else 0) ∧
        (s - 1).factorization p % 3 = (if p = t then 1 else 0) := by
  obtain ⟨M, hM, c, hc⟩ := exists_unit_predecessor_classes T hT
  have hred : ∀ a ∈ T.image c, a.Coprime M := by
    intro a ha
    obtain ⟨t, ht, rfl⟩ := Finset.mem_image.mp ha
    exact (hc t ht).1
  obtain ⟨L, hL, hprimes⟩ := hInterval M hM (T.image c) hred L₀
  refine ⟨L, hL, fun t ht => ?_⟩
  obtain ⟨r, s, hrs, hr, hrL, hrU, hrmod, hs, hsL, hsU, hsmod⟩ :=
    hprimes (c t) (Finset.mem_image_of_mem c ht)
  exact ⟨r, s, hrs, hr, hrL, hrU, hs, hsL, hsU, fun p hp =>
    ⟨(hc t ht).2 r hr.two_le hrmod p hp, (hc t ht).2 s hs.two_le hsmod p hp⟩⟩

private theorem select_correction_set {T : Finset ℕ} {L t : ℕ}
    {r s : ℕ} (hrs : r ≠ s) (hr : r.Prime ∧ L < r ∧ r < 2 * L)
    (hs : s.Prime ∧ L < s ∧ s < 2 * L)
    (hval : ∀ p ∈ T, (r - 1).factorization p % 3 = (if p = t then 1 else 0) ∧
      (s - 1).factorization p % 3 = (if p = t then 1 else 0))
    (b : ℕ) (hb : b < 3) :
    ∃ R : Finset ℕ, (∀ x ∈ R, x.Prime ∧ L < x ∧ x < 2 * L ∧
      ∀ p ∈ T, (x - 1).factorization p % 3 = if p = t then 1 else 0) ∧
      ∀ p ∈ T, (∑ x ∈ R, (x - 1).factorization p) % 3 = if p = t then b else 0 := by
  have hcases : b = 0 ∨ b = 1 ∨ b = 2 := by omega
  rcases hcases with rfl | rfl | rfl
  · exact ⟨∅, by simp, by simp⟩
  · refine ⟨{r}, ?_, ?_⟩
    · intro x hx
      obtain rfl := Finset.mem_singleton.mp hx
      exact ⟨hr.1, hr.2.1, hr.2.2, fun p hp => (hval p hp).1⟩
    · intro p hp
      simpa using (hval p hp).1
  · refine ⟨{r, s}, ?_, ?_⟩
    · intro x hx
      simp only [Finset.mem_insert, Finset.mem_singleton] at hx
      rcases hx with rfl | rfl
      · exact ⟨hr.1, hr.2.1, hr.2.2, fun p hp => (hval p hp).1⟩
      · exact ⟨hs.1, hs.2.1, hs.2.2, fun p hp => (hval p hp).2⟩
    · intro p hp
      have h := hval p hp
      rw [Finset.sum_insert (by simpa using hrs), Finset.sum_singleton, Nat.add_mod]
      rw [h.1, h.2]
      split <;> decide

private def PredecessorClosed (S : Finset ℕ) : Prop :=
  ∀ r ∈ S, ∀ p, p.Prime → p ∣ r - 1 → p ∈ S

/-- Complete a prescribed support and every predecessor valuation on the exclusive set.
All analytic input is in the common dyadic cutoff hypothesis. -/
private theorem exists_common_support (hInterval : IntervalPrimes) {T P : Finset ℕ}
    (hT : PrimeSet T) (hP : PrimeSet P) (residue bound : ℕ → ℕ) :
    ∃ C : Finset ℕ, PrimeSet C ∧ Disjoint T C ∧ P ⊆ T ∪ C ∧ PredecessorClosed (T ∪ C) ∧
      ∀ p ∈ T, predecessorVal C p ≡ residue p [MOD 3] ∧ bound p ≤ predecessorVal C p := by
  obtain ⟨B, hB⟩ := exists_common_lower_bound hT bound
  let L₀ := max 3 (max B ((T ∪ P).sup id))
  obtain ⟨L, hL, hcorr⟩ := exists_corrections hInterval hT L₀
  have hL3 : 3 ≤ L := (le_max_left _ _).trans hL
  have hBL : B ≤ L := (le_max_left _ _).trans ((le_max_right _ _).trans hL)
  have hsmall r (hr : r ∈ T ∪ P) : r ≤ L :=
    (Finset.le_sup (f := id) hr).trans ((le_max_right _ _).trans ((le_max_right _ _).trans hL))
  let C₀ := smallCommon T L
  have hC₀ : PrimeSet C₀ := smallCommon_prime T L
  have small_mem {p : ℕ} (hp : p.Prime) (hpl : p ≤ L) : p ∈ T ∪ C₀ := by
    by_cases hpT : p ∈ T
    · exact Finset.mem_union_left _ hpT
    · exact Finset.mem_union_right _ (mem_smallCommon.mpr ⟨hpl, hp, hpT⟩)
  let need (p : ℕ) := (residue p % 3 + 3 - predecessorVal C₀ p % 3) % 3
  have select (t : ℕ) (ht : t ∈ T) :
      ∃ R : Finset ℕ, (∀ x ∈ R, x.Prime ∧ L < x ∧ x < 2 * L ∧
        ∀ p ∈ T, (x - 1).factorization p % 3 = if p = t then 1 else 0) ∧
        ∀ p ∈ T, (∑ x ∈ R, (x - 1).factorization p) % 3 = if p = t then need t else 0 := by
    obtain ⟨r, s, hrs, hr, hrL, hrU, hs, hsL, hsU, hval⟩ := hcorr t ht
    exact select_correction_set hrs ⟨hr, hrL, hrU⟩ ⟨hs, hsL, hsU⟩ hval
      (need t) (Nat.mod_lt _ (by decide))
  classical
  choose R hR hsum using select
  let corrections (t : ℕ) : Finset ℕ := if ht : t ∈ T then R t ht else ∅
  have corr_mem {t x : ℕ} (ht : t ∈ T) (hx : x ∈ corrections t) :
      x.Prime ∧ L < x ∧ x < 2 * L ∧
        ∀ p ∈ T, (x - 1).factorization p % 3 = if p = t then 1 else 0 :=
    hR t ht x (by simpa [corrections, ht] using hx)
  have hpair : Set.PairwiseDisjoint (↑T : Set ℕ) corrections := by
    intro t ht u hu htu
    refine Finset.disjoint_left.mpr fun x hxt hxu => ?_
    have h1 := (corr_mem ht hxt).2.2.2 t ht
    have h0 := (corr_mem hu hxu).2.2.2 t ht
    simp [htu] at h1 h0
    omega
  let extra := T.biUnion corrections
  have extra_mem {x : ℕ} (hx : x ∈ extra) : x.Prime ∧ L < x ∧ x < 2 * L := by
    obtain ⟨t, ht, hx⟩ := Finset.mem_biUnion.mp hx
    obtain ⟨hp, hl, hu, _⟩ := corr_mem ht hx
    exact ⟨hp, hl, hu⟩
  have hExtra : PrimeSet extra := fun _ hx => (extra_mem hx).1
  have hDisj : Disjoint C₀ extra := Finset.disjoint_left.mpr fun _ hs he =>
    (not_le_of_gt (extra_mem he).2.1) (mem_smallCommon.mp hs).1
  have hVal {p : ℕ} (hp : p ∈ T) : predecessorVal extra p % 3 = need p := by
    rw [predecessorVal_eq_sum hExtra, Finset.sum_biUnion hpair]
    have hmod : (∑ t ∈ T, ∑ x ∈ corrections t, (x - 1).factorization p) ≡
        (∑ t ∈ T, if p = t then need t else 0) [MOD 3] := by
      apply Nat.ModEq.sum
      intro t ht
      dsimp only [Nat.ModEq]
      rw [show ∑ x ∈ corrections t, (x - 1).factorization p =
          ∑ x ∈ R t ht, (x - 1).factorization p by simp [corrections, ht], hsum t ht p hp]
      split
      · exact (Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide))).symm
      · rfl
    have hsingle : (∑ t ∈ T, if p = t then need t else 0) = need p := by
      rw [Finset.sum_eq_single_of_mem p hp]
      · simp
      · intro t _ htp
        simp [Ne.symm htp]
    rw [hsingle] at hmod
    exact hmod.trans (Nat.mod_eq_of_lt (Nat.mod_lt _ (by decide)))
  let C := C₀ ∪ extra
  have hC : PrimeSet C := fun p hp => (Finset.mem_union.mp hp).elim (hC₀ p) (hExtra p)
  have hSubset : T ∪ C₀ ⊆ T ∪ C := by
    intro p hp
    exact (Finset.mem_union.mp hp).elim (Finset.mem_union_left _)
      (fun h => Finset.mem_union_right _ (Finset.mem_union_left _ h))
  refine ⟨C, hC, Finset.disjoint_left.mpr ?_, ?_, ?_, ?_⟩
  · intro t ht htC
    rcases Finset.mem_union.mp htC with hs | he
    · exact (mem_smallCommon.mp hs).2.2 ht
    · exact (not_le_of_gt (extra_mem he).2.1) (hsmall t (Finset.mem_union_left _ ht))
  · intro p hp
    exact hSubset (small_mem (hP p hp) (hsmall p (Finset.mem_union_right _ hp)))
  · intro r hr p hp hd
    apply hSubset
    apply small_mem hp
    have hpred (hr : r.Prime) (hbound : r ≤ L) : p ≤ L :=
      (Nat.le_of_dvd (by have := hr.two_le; omega) hd).trans (by omega)
    rcases Finset.mem_union.mp hr with ht | hc
    · exact hpred (hT r ht) (hsmall r (Finset.mem_union_left _ ht))
    · rcases Finset.mem_union.mp hc with hs | he
      · exact hpred (hC₀ r hs) (mem_smallCommon.mp hs).1
      · obtain ⟨hr, hrL, hrU⟩ := extra_mem he
        exact (prime_dvd_predecessor_lt_of_lt_two_mul hL3 hr hrL hrU hp hd).le
  · intro p hp
    change predecessorVal (C₀ ∪ extra) p ≡ residue p [MOD 3] ∧ _
    rw [predecessorVal_union hC₀ hExtra hDisj]
    refine ⟨?_, ?_⟩
    · have hex := hVal hp
      dsimp [Nat.ModEq]
      rw [Nat.add_mod, hex]
      dsimp [need]
      omega
    · have hlower := (hB p hp).trans
        (predecessorVal_mono hC₀ (smallCommon_mono T hBL) p)
      omega

open Filter

/-- A finite set of reduced classes admits arbitrarily large common dyadic cutoffs. -/
private theorem intervalPrimes : IntervalPrimes := by
  intro M hM classes hCoprime L₀
  have hClasses : ∀ᶠ L : ℕ in atTop, ∀ c ∈ classes, ∃ r s : ℕ, r ≠ s ∧
      r.Prime ∧ L < r ∧ r < 2 * L ∧ r ≡ c [MOD M] ∧
      s.Prime ∧ L < s ∧ s < 2 * L ∧ s ≡ c [MOD M] := by
    refine classes.eventually_all.mpr ?_
    intro c hc
    apply (D5.S3.Weil.PrimeNumberTheorem.DyadicProgressionPrimes.eventually_two_primes_modEq (by omega : 0 < M) (hCoprime c hc)).mono
    intro L h
    obtain ⟨r, s, hrL, hr2L, hrPrime, hrClass, hsL, hs2L, hsPrime, hsClass, hne⟩ := h
    exact ⟨r, s, hne, hrPrime, hrL, hr2L, hrClass, hsPrime, hsL, hs2L, hsClass⟩
  exact ((eventually_ge_atTop L₀).and hClasses).exists

private def signedVal (A B p : ℕ) : ℤ := (A.factorization p : ℤ) - B.factorization p

private theorem signedVal_bounded (A B : ℕ) :
    ∃ N, ∀ p, p.Prime → N < p → signedVal A B p = 0 := by
  refine ⟨max A B, fun p _ hp => ?_⟩
  simp [signedVal, Nat.factorization_eq_zero_of_lt ((le_max_left _ _).trans_lt hp),
    Nat.factorization_eq_zero_of_lt ((le_max_right _ _).trans_lt hp)]

private def primePowerProduct (S : Finset ℕ) (u : ℕ → ℕ) : ℕ := ∏ p ∈ S, p ^ u p

private theorem primePowerProduct_ne_zero {S : Finset ℕ} (hS : PrimeSet S) (u : ℕ → ℕ) :
    primePowerProduct S u ≠ 0 :=
  Finset.prod_ne_zero_iff.mpr fun p hp => pow_ne_zero _ (hS p hp).ne_zero

private theorem factorization_primePowerProduct {S : Finset ℕ} (hS : PrimeSet S)
    (u : ℕ → ℕ) (p : ℕ) :
    (primePowerProduct S u).factorization p = if p ∈ S then u p else 0 := by
  rw [primePowerProduct, Nat.factorization_prod_apply (fun r hr => pow_ne_zero _ (hS r hr).ne_zero)]
  calc
    (∑ r ∈ S, (r ^ u r).factorization p) = ∑ r ∈ S, if p = r then u r else 0 := by
      apply Finset.sum_congr rfl
      intro r hr
      rw [(hS r hr).factorization_pow]
      simp [Finsupp.single_apply, eq_comm]
    _ = _ := by
      by_cases hp : p ∈ S
      · rw [Finset.sum_eq_single_of_mem p hp]
        · simp [hp]
        · intro r _ h
          simp [Ne.symm h]
      · rw [Finset.sum_eq_zero]
        · simp [hp]
        · intro r hr
          simp [show p ≠ r from fun h => hp (h ▸ hr)]

private theorem primeFactors_primePowerProduct {S : Finset ℕ} (hS : PrimeSet S)
    {u : ℕ → ℕ} (hu : ∀ p ∈ S, 0 < u p) :
    (primePowerProduct S u).primeFactors = S := by
  ext p
  rw [← Nat.support_factorization, Finsupp.mem_support_iff, factorization_primePowerProduct hS]
  by_cases hp : p ∈ S <;> simp [hp, (fun h => (hu p h).ne')]

private theorem factorization_mul_apply {a b : ℕ} (ha : a ≠ 0) (hb : b ≠ 0) (p : ℕ) :
    (a * b).factorization p = a.factorization p + b.factorization p := by
  rw [Nat.factorization_mul ha hb, Finsupp.add_apply]

private theorem factorization_pow_apply (a k p : ℕ) :
    (a ^ k).factorization p = k * a.factorization p := by
  simp [Nat.factorization_pow]

/-- The valuation of the totient of a square, including the predecessor contributions
from every prime in its support. -/
private theorem squareTotient_factorization {m : ℕ} (hm : m ≠ 0) (p : ℕ) :
    (Nat.totient (m ^ 2)).factorization p =
      (if p ∈ m.primeFactors then 2 * m.factorization p - 1 else 0) +
        predecessorVal m.primeFactors p := by
  have hS : PrimeSet m.primeFactors := fun _ h => Nat.prime_of_mem_primeFactors h
  rw [Nat.totient_eq_prod_factorization (pow_ne_zero _ hm),
    Nat.prod_factorization_eq_prod_primeFactors, Nat.primeFactors_pow _ (by decide)]
  simp only [factorization_pow_apply]
  rw [Finset.prod_mul_distrib]
  let u (r : ℕ) := 2 * m.factorization r - 1
  change (primePowerProduct m.primeFactors u * predecessorProduct m.primeFactors).factorization p = _
  rw [factorization_mul_apply (primePowerProduct_ne_zero hS u) (predecessorProduct_ne_zero hS),
    factorization_primePowerProduct hS]
  rfl

private theorem squareTotient_factorization_product {S : Finset ℕ} (hS : PrimeSet S)
    {u : ℕ → ℕ} (hu : ∀ p ∈ S, 0 < u p) (p : ℕ) :
    (Nat.totient ((primePowerProduct S u) ^ 2)).factorization p =
      (if p ∈ S then 2 * u p - 1 else 0) + predecessorVal S p := by
  rw [squareTotient_factorization (primePowerProduct_ne_zero hS _),
    primeFactors_primePowerProduct hS hu, factorization_primePowerProduct hS]
  split <;> simp_all

private theorem predecessorVal_eq_zero_of_closed {S T : Finset ℕ} (hclosed : PredecessorClosed S)
    (hT : PrimeSet T) (hsub : T ⊆ S) {p : ℕ} (hp : p.Prime) (hpS : p ∉ S) :
    predecessorVal T p = 0 := by
  rw [predecessorVal_eq_sum hT]
  exact Finset.sum_eq_zero fun r hr => Nat.factorization_eq_zero_of_not_dvd
    (fun hd => hpS (hclosed r (hsub hr) p hp hd))

private def residual (e : ℕ → ℤ) (T C : Finset ℕ) (p : ℕ) : ℤ :=
  e p - 3 * predecessorVal T p + 2 * predecessorVal C p

private theorem residual_parity {e : ℕ → ℤ} {T C : Finset ℕ}
    (hpar : ParitySupport e T) {p : ℕ} (hp : p.Prime) :
    residual e T C p % 2 = indicator T p := by
  have h := hpar.2 p hp
  unfold residual
  by_cases ht : p ∈ T <;> simp only [indicator, ht, ite_true, ite_false] at h ⊢ <;> omega

private theorem signedVal_cross_eq {A B X Y : ℕ}
    (hA : A ≠ 0) (hB : B ≠ 0) (hX : X ≠ 0) (hY : Y ≠ 0) :
    (∀ p, p.Prime → 3 * (X.factorization p : ℤ) - 5 * Y.factorization p = signedVal A B p) ↔
      B * X ^ 3 = A * Y ^ 5 := by
  have hleft := mul_ne_zero hB (pow_ne_zero 3 hX)
  have hright := mul_ne_zero hA (pow_ne_zero 5 hY)
  have expand (p : ℕ) :
      (B * X ^ 3).factorization p = (A * Y ^ 5).factorization p ↔
      3 * (X.factorization p : ℤ) - 5 * Y.factorization p = signedVal A B p := by
    rw [factorization_mul_apply hB (pow_ne_zero _ hX),
      factorization_mul_apply hA (pow_ne_zero _ hY),
      factorization_pow_apply, factorization_pow_apply]
    unfold signedVal
    omega
  constructor
  · intro h
    apply Nat.factorization_inj hleft hright
    ext p
    by_cases hp : p.Prime
    · exact (expand p).mpr (h p hp)
    · simp [hp]
  · intro h p _
    exact (expand p).mp (congrArg (fun a : ℕ => a.factorization p) h)

private theorem question3_1_cross_mul (hInterval : IntervalPrimes) {A B : ℕ}
    (hA : 0 < A) (hB : 0 < B) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ n.primeFactors ⊆ m.primeFactors ∧
      B * (Nat.totient (m ^ 2)) ^ 3 = A * (Nat.totient (n ^ 2)) ^ 5 := by
  classical
  let e := signedVal A B
  obtain ⟨T, hpar⟩ := exists_paritySupport (signedVal_bounded A B)
  have hT := hpar.1
  let P := A.primeFactors ∪ B.primeFactors
  have hP : PrimeSet P := fun p hp =>
    (Finset.mem_union.mp hp).elim Nat.prime_of_mem_primeFactors Nat.prime_of_mem_primeFactors
  let residue (p : ℕ) := (e p % 3).toNat
  let bound (p : ℕ) := (3 + 3 * (predecessorVal T p : ℤ) - e p).toNat
  obtain ⟨C, hC, hTC, hPsub, hclosed, hmod⟩ :=
    exists_common_support hInterval hT hP residue bound
  let d := residual e T C
  have exT (p : ℕ) (hp : p ∈ T) :
      ∃ u : ℕ, 0 < u ∧ 3 * (2 * (u : ℤ) - 1) = d p := by
    have hm := hmod p hp
    have h2 := residual_parity (C := C) hpar (hT p hp)
    have h3 : d p % 3 = 0 := by
      have he : (0 : ℤ) ≤ e p % 3 := Int.emod_nonneg _ (by decide)
      have hv := hm.1
      change predecessorVal C p % 3 = residue p % 3 at hv
      dsimp [residue] at hv
      have hcast : ((e p % 3).toNat : ℤ) = e p % 3 := Int.toNat_of_nonneg he
      dsimp [d, residual]
      omega
    have hmin : 3 ≤ d p := by
      have hh := hm.2
      dsimp [bound] at hh
      dsimp [d, residual]
      omega
    exact exclusive_exponent _ h3 (by simpa [d, indicator, hp] using h2) hmin
  have exC (p : ℕ) (hp : p ∈ C) :
      ∃ u w : ℕ, 0 < u ∧ 0 < w ∧ 6 * (u : ℤ) - 10 * (w : ℤ) + 2 = d p := by
    have h2 := residual_parity (C := C) hpar (hC p hp)
    have hnT : p ∉ T := fun h => Finset.disjoint_left.mp hTC h hp
    exact common_exponents _ (by simpa [d, indicator, hnT] using h2)
  choose uT huT hexT using exT
  choose uC wC huC hwC hexC using exC
  let S := T ∪ C
  have hS : PrimeSet S := fun p hp => (Finset.mem_union.mp hp).elim (hT p) (hC p)
  let u (p : ℕ) : ℕ := if hp : p ∈ T then uT p hp else if hc : p ∈ C then uC p hc else 0
  let w (p : ℕ) : ℕ := if hp : p ∈ C then wC p hp else 0
  have hu : ∀ p ∈ S, 0 < u p := by
    intro p hp
    by_cases ht : p ∈ T
    · simpa [u, ht] using huT p ht
    · have hc := (Finset.mem_union.mp hp).resolve_left ht
      simpa [u, ht, hc] using huC p hc
  have hw : ∀ p ∈ C, 0 < w p := by
    intro p hp
    simpa [w, hp] using hwC p hp
  let m := primePowerProduct S u
  let n := primePowerProduct C w
  have hm : 0 < m := Nat.pos_of_ne_zero (primePowerProduct_ne_zero hS u)
  have hn : 0 < n := Nat.pos_of_ne_zero (primePowerProduct_ne_zero hC w)
  refine ⟨m, n, hm, hn, ?_, ?_⟩
  · dsimp [m, n]
    rw [primeFactors_primePowerProduct hS hu, primeFactors_primePowerProduct hC hw]
    exact Finset.subset_union_right
  · apply (signedVal_cross_eq hA.ne' hB.ne'
      (Nat.totient_pos.mpr (pow_pos hm _)).ne' (Nat.totient_pos.mpr (pow_pos hn _)).ne').mp
    intro p hp
    dsimp [m, n]
    rw [squareTotient_factorization_product hS hu, squareTotient_factorization_product hC hw,
      predecessorVal_union hT hC hTC]
    change _ = e p
    by_cases ht : p ∈ T
    · have hnC := Finset.disjoint_left.mp hTC ht
      have hs : p ∈ S := Finset.mem_union_left _ ht
      have hx := hexT p ht
      have hpos := huT p ht
      have hup : u p = uT p ht := by simp [u, ht]
      simp only [hs, hnC, ite_true, ite_false, Nat.cast_add, Nat.cast_zero, hup]
      dsimp [d, residual] at hx
      omega
    · by_cases hc : p ∈ C
      · have hs : p ∈ S := Finset.mem_union_right _ hc
        have hx := hexC p hc
        have hpos := huC p hc
        have hwpos := hwC p hc
        have hup : u p = uC p hc := by simp [u, ht, hc]
        have hwp : w p = wC p hc := by simp [w, hc]
        simp only [hs, hc, ite_true, Nat.cast_add, hup, hwp]
        dsimp [d, residual] at hx
        omega
      · have hns : p ∉ S := by simp [S, ht, hc]
        have hzT := predecessorVal_eq_zero_of_closed hclosed hT Finset.subset_union_left hp hns
        have hzC := predecessorVal_eq_zero_of_closed hclosed hC Finset.subset_union_right hp hns
        have hnP : p ∉ P := fun h => hns (hPsub h)
        have hza : A.factorization p = 0 :=
          Finsupp.notMem_support_iff.mp (by
            rw [Nat.support_factorization]
            exact fun h => hnP (Finset.mem_union_left _ h))
        have hzb : B.factorization p = 0 :=
          Finsupp.notMem_support_iff.mp (by
            rw [Nat.support_factorization]
            exact fun h => hnP (Finset.mem_union_right _ h))
        simp [hns, hc, hzT, hzC, e, signedVal, hza, hzb]

/-- The denominator witness can have its prime support contained in the numerator's. -/
theorem representWithNestedSupport (q : ℚ) (hq : 0 < q) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧ n.primeFactors ⊆ m.primeFactors ∧
      q = (Nat.totient (m ^ 2) : ℚ) ^ 3 / (Nat.totient (n ^ 2) : ℚ) ^ 5 := by
  have hnum := Rat.num_pos.mpr hq
  have hA : 0 < q.num.toNat := by omega
  obtain ⟨m, n, hm, hn, hs, h⟩ := question3_1_cross_mul intervalPrimes hA q.pos
  refine ⟨m, n, hm, hn, hs, ?_⟩
  have hden : (q.den : ℚ) ≠ 0 := by exact_mod_cast q.pos.ne'
  have htot : (Nat.totient (n ^ 2) : ℚ) ^ 5 ≠ 0 := by
    exact pow_ne_zero _ (by exact_mod_cast (Nat.totient_pos.mpr (pow_pos hn 2)).ne')
  have hq' : q = (q.num.toNat : ℚ) / (q.den : ℚ) := by
    rw [← Int.cast_natCast, Int.toNat_of_nonneg hnum.le, Rat.num_div_den]
  rw [hq', div_eq_div_iff hden htot]
  have h' : q.num.toNat * (Nat.totient (n ^ 2)) ^ 5 =
      (Nat.totient (m ^ 2)) ^ 3 * q.den := h.symm.trans (mul_comm _ _)
  exact_mod_cast h'

/-- Zhang–Chen–Li–Yuan, Question 3.1. -/
theorem result (q : ℚ) (hq : 0 < q) :
    ∃ m n : ℕ, 0 < m ∧ 0 < n ∧
      q = (Nat.totient (m ^ 2) : ℚ) ^ 3 / (Nat.totient (n ^ 2) : ℚ) ^ 5 := by
  obtain ⟨m, n, hm, hn, _, hqmn⟩ := representWithNestedSupport q hq
  exact ⟨m, n, hm, hn, hqmn⟩

end D5.S3.Arith.Factorization.ZhangTotientQuotient
