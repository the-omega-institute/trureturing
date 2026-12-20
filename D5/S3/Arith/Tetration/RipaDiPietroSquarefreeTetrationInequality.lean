/- GID: D5/S3/Arith/Tetration/RipaDiPietroSquarefreeTetrationInequality
   generality: G
   mirror-B: D5/B/S3/Arith/Tetration/RipaDiPietroSquarefreeTetrationInequality
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: For every composite squarefree radix r > 1 and base a > 1 with r ∤ a, the eventual tetration speed of a is at least the minimum of its prime-factor speeds. -/

/-
admission_basis: open-problem-resolution (#24512; candidate Proved)
proof_shape: modular stabilization, prime-local valuation recurrences, eventual minimum,
  and multiplicative closure of congruence thresholds.
-/

import Mathlib.Algebra.BigOperators.ModEq
import Mathlib.Data.Finset.Max
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Data.Nat.Hyperoperation
import Mathlib.Data.Nat.Squarefree
import Mathlib.NumberTheory.Multiplicity
import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.PowModTotient
import Mathlib.Order.Filter.AtTopBot.Basic
import Mathlib.Order.Filter.Finite

set_option autoImplicit false
set_option relaxedAutoImplicit false

namespace D5.S3.Arith.Tetration.RipaDiPietroSquarefreeTetrationInequality

/-! Ripà–Di Pietro, Appendix B, equation (3.4). For a squarefree radix, the
product of its distinct prime factors is the radix itself. -/

/-- The radix-r congruence speed at positive height b equals v. -/
def IsSpeedAt (r a b v : ℕ) : Prop :=
  1 ≤ b ∧ ∃ n : ℕ,
    Nat.ModEq (r ^ n) (hyperoperation 4 a (b - 1)) (hyperoperation 4 a b) ∧
    ¬ Nat.ModEq (r ^ (n + 1)) (hyperoperation 4 a (b - 1)) (hyperoperation 4 a b) ∧
    Nat.ModEq (r ^ (n + v)) (hyperoperation 4 a b) (hyperoperation 4 a (b + 1)) ∧
    ¬ Nat.ModEq (r ^ (n + v + 1)) (hyperoperation 4 a b) (hyperoperation 4 a (b + 1))

/-- The source's eventual constant value, without choosing an undefined minimum height. -/
def IsConstantSpeed (r a v : ℕ) : Prop :=
  ∃ B : ℕ, 1 ≤ B ∧ ∀ b : ℕ, B ≤ b → IsSpeedAt r a b v

/-- The speeds of a and of all its distinct prime divisors exist with these values. -/
def IsSourceSpeeds (r a v : ℕ) (w : ℕ → ℕ) : Prop :=
  IsConstantSpeed r a v ∧
    ∀ p : ℕ, p ∈ a.primeFactors → IsConstantSpeed r p (w p)

/-- Conjecture 3.1, equation (3.4), composite squarefree branch only.
The minimum is expressed by an attaining prime divisor and its defining inequalities.
Existence of the source's implicit constant speeds is part of the assertion. -/
def claim : Prop :=
  ∀ r : ℕ, 1 < r → Squarefree r → ¬ Nat.Prime r →
    ∀ a : ℕ, 1 < a → ¬ r ∣ a →
      (∃ (v : ℕ) (w : ℕ → ℕ), IsSourceSpeeds r a v w) ∧
      ∀ (v : ℕ) (w : ℕ → ℕ), IsSourceSpeeds r a v w →
        ∃ p : ℕ, p ∈ a.primeFactors ∧
          (∀ q : ℕ, q ∈ a.primeFactors → w p ≤ w q) ∧ w p ≤ v

/-! ## Modular stabilization -/

/-- A tower of height zero is 1. -/
private def tower (x : ℕ) : ℕ → ℕ
  | 0 => 1
  | h + 1 => x ^ tower x h

private theorem tower_lt_succ {x : ℕ} (hx : 1 < x) (h : ℕ) :
    tower x h < tower x (h + 1) := by
  change tower x h < x ^ tower x h
  exact Nat.lt_pow_self hx

private theorem height_lt_tower {x : ℕ} (hx : 1 < x) (h : ℕ) : h < tower x h := by
  induction h with
  | zero => exact Nat.zero_lt_one
  | succ h ih => exact lt_of_le_of_lt (Nat.succ_le_of_lt ih) (tower_lt_succ hx h)

/--
Adjacent towers agree modulo a positive modulus `m` from height `m - 1` onward.
This uses the exponent-period descent of Shapiro–Shapiro, Corollary 2.11,
with Euler's totient on each prime power where the base is a unit.
-/
private theorem tower_modEq_succ {x : ℕ} (hx : 1 < x) (m : ℕ) :
    0 < m → ∀ h, m ≤ h + 1 → Nat.ModEq m (tower x h) (tower x (h + 1)) := by
  induction m using Nat.strong_induction_on with
  | h m ih =>
    intro hm h hh
    cases h with
    | zero =>
      have hm1 : m = 1 := by omega
      simp only [hm1, Nat.modEq_one]
    | succ j =>
      apply (Nat.modEq_iff_dvd' (tower_lt_succ hx (j + 1)).le).2
      apply (Nat.dvd_iff_prime_pow_dvd_dvd _ _).2
      intro p k hp hpk
      apply (Nat.modEq_iff_dvd' (tower_lt_succ hx (j + 1)).le).1
      by_cases hk : k = 0
      · simp only [hk, pow_zero, Nat.modEq_one]
      change Nat.ModEq (p ^ k) (x ^ tower x j) (x ^ tower x (j + 1))
      have hpow_le : p ^ k ≤ m := Nat.le_of_dvd hm hpk
      by_cases hpx : p ∣ x
      · have hkpow : k < p ^ k := Nat.lt_pow_self hp.one_lt
        have hj := height_lt_tower hx j
        have hlarge : k ≤ tower x j := by omega
        have hleft : p ^ k ∣ x ^ tower x j := pow_dvd_pow_of_dvd_of_le hpx hlarge
        have hright : p ^ k ∣ x ^ tower x (j + 1) :=
          pow_dvd_pow_of_dvd_of_le hpx (hlarge.trans (tower_lt_succ hx j).le)
        exact hleft.modEq_zero_nat.trans hright.zero_modEq_nat
      · have hpow : 1 < p ^ k := Nat.one_lt_pow hk hp.one_lt
        have htot : (p ^ k).totient < p ^ k := Nat.totient_lt (p ^ k) hpow
        have hexponents : Nat.ModEq (p ^ k).totient (tower x j) (tower x (j + 1)) :=
          ih (p ^ k).totient (htot.trans_le hpow_le)
            (Nat.totient_pos.mpr (zero_lt_one.trans hpow)) j (by omega)
        have hcoprime : x.Coprime (p ^ k) := hp.coprime_pow_of_not_dvd hpx
        change tower x j % (p ^ k).totient = tower x (j + 1) % (p ^ k).totient at hexponents
        change x ^ tower x j % (p ^ k) = x ^ tower x (j + 1) % (p ^ k)
        rw [Nat.pow_totient_mod (k := tower x j) hpow hcoprime,
          Nat.pow_totient_mod (k := tower x (j + 1)) hpow hcoprime, hexponents]

private theorem eventually_tower_modEq_succ {x m : ℕ} (hx : 1 < x) (hm : 0 < m) :
    ∃ H, ∀ h ≥ H, Nat.ModEq m (tower x h) (tower x (h + 1)) := by
  refine ⟨m - 1, fun h hh => tower_modEq_succ hx m hm h ?_⟩
  omega

/-! ## Prime-local valuations -/

private def localExponent (q : ℕ) : ℕ := if q = 2 then 2 else q - 1
private def localOffset (q : ℕ) : ℕ := if q = 2 then 1 else 0

private def localIncrement (q x : ℕ) : ℕ :=
  padicValNat q (x ^ localExponent q - 1) - localOffset q

private def towerDiff (x h : ℕ) : ℕ := tower x (h + 1) - tower x h

private theorem towerDiff_pos {x : ℕ} (hx : 1 < x) (h : ℕ) : 0 < towerDiff x h :=
  Nat.sub_pos_of_lt (tower_lt_succ hx h)

private theorem towerDiff_succ {x : ℕ} (hx : 1 < x) (h : ℕ) :
    towerDiff x (h + 1) = tower x (h + 1) * (x ^ towerDiff x h - 1) := by
  have hsum : tower x h + towerDiff x h = tower x (h + 1) :=
    Nat.add_sub_of_le (tower_lt_succ hx h).le
  calc
    towerDiff x (h + 1) = x ^ tower x (h + 1) - x ^ tower x h := rfl
    _ = x ^ (tower x h + towerDiff x h) - x ^ tower x h := by rw [hsum]
    _ = x ^ tower x h * (x ^ towerDiff x h - 1) := by
      rw [pow_add, Nat.mul_sub, mul_one]
    _ = tower x (h + 1) * (x ^ towerDiff x h - 1) := rfl

private theorem one_lt_pow_towerDiff {x : ℕ} (hx : 1 < x) (h : ℕ) :
    1 < x ^ towerDiff x h :=
  Nat.one_lt_pow (ne_of_gt (towerDiff_pos hx h)) hx

private theorem padicValNat_towerDiff_succ {q x : ℕ} [Fact q.Prime]
    (hx : 1 < x) (h : ℕ) :
    padicValNat q (towerDiff x (h + 1)) =
      padicValNat q (x ^ tower x h) + padicValNat q (x ^ towerDiff x h - 1) := by
  have hx0 : x ≠ 0 := by omega
  rw [towerDiff_succ hx h]
  exact padicValNat.mul (pow_ne_zero (tower x h) hx0)
    (Nat.sub_ne_zero_of_lt (one_lt_pow_towerDiff hx h))

private theorem padicValNat_towerDiff_succ_of_not_dvd {q x : ℕ}
    (hq : q.Prime) (hx : 1 < x) (hqx : ¬ q ∣ x) (h : ℕ) :
    padicValNat q (towerDiff x (h + 1)) = padicValNat q (x ^ towerDiff x h - 1) := by
  letI : Fact q.Prime := ⟨hq⟩
  have hpow : ¬ q ∣ x ^ tower x h := fun hd => hqx (hq.dvd_of_dvd_pow hd)
  rw [padicValNat_towerDiff_succ hx h, padicValNat.eq_zero_of_not_dvd hpow, zero_add]

/-- At an odd prime, a single stabilized congruence suffices for the increment at height `h`. -/
private theorem padicValNat_towerDiff_succ_odd {q x h : ℕ} (hq : q.Prime) (hq2 : q ≠ 2)
    (hx : 1 < x) (hqx : ¬ q ∣ x)
    (hstable : Nat.ModEq (q - 1) (tower x h) (tower x (h + 1))) :
    padicValNat q (towerDiff x (h + 1)) =
      padicValNat q (towerDiff x h) + padicValNat q (x ^ (q - 1) - 1) := by
  letI : Fact q.Prime := ⟨hq⟩
  have hpred : 0 < q - 1 := Nat.sub_pos_of_lt hq.one_lt
  have hxpow : 1 < x ^ (q - 1) := Nat.one_lt_pow (ne_of_gt hpred) hx
  have hcoprime : x.Coprime q := (hq.coprime_iff_not_dvd.mpr hqx).symm
  have hfermat : Nat.ModEq q (x ^ (q - 1)) 1 := by
    simpa only [Nat.totient_prime hq] using Nat.ModEq.pow_totient hcoprime
  have hdiv : q ∣ x ^ (q - 1) - 1 := hfermat.symm.dvd'
  have hunit : ¬ q ∣ x ^ (q - 1) := fun hd => hqx (hq.dvd_of_dvd_pow hd)
  have hdiff : q - 1 ∣ towerDiff x h := hstable.dvd'
  obtain ⟨t, ht⟩ := hdiff
  have ht0 : t ≠ 0 := by
    intro hzero
    exact (ne_of_gt (towerDiff_pos hx h)) (by simpa only [hzero, mul_zero] using ht)
  have hpredUnit : ¬ q ∣ q - 1 := by
    intro hd
    have hle := Nat.le_of_dvd hpred hd
    omega
  have hval : padicValNat q (towerDiff x h) = padicValNat q t := by
    rw [ht, padicValNat.mul (ne_of_gt hpred) ht0,
      padicValNat.eq_zero_of_not_dvd hpredUnit, zero_add]
  have hlte := padicValNat.pow_sub_pow (p := q) (y := 1)
    (hq.odd_of_ne_two hq2) hxpow hdiv hunit ht0
  rw [padicValNat_towerDiff_succ_of_not_dvd hq hx hqx h, hval, ht, pow_mul]
  simpa only [one_pow] using hlte.trans (Nat.add_comm _ _)

/-- For an odd base the prime-two increment holds at every height. -/
private theorem padicValNat_towerDiff_succ_two {x : ℕ} (hx : 1 < x) (h2x : ¬ 2 ∣ x) (h : ℕ) :
    padicValNat 2 (towerDiff x (h + 1)) =
      padicValNat 2 (towerDiff x h) + (padicValNat 2 (x ^ 2 - 1) - 1) := by
  letI : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩
  have hxmod : Nat.ModEq 2 x 1 := by
    have hmod : x % 2 ≠ 0 := fun hd => h2x (Nat.dvd_iff_mod_eq_zero.mpr hd)
    change x % 2 = 1 % 2
    omega
  have htower (j : ℕ) : Nat.ModEq 2 (tower x j) 1 := by
    cases j with
    | zero => exact Nat.ModEq.refl 1
    | succ j =>
      change Nat.ModEq 2 (x ^ tower x j) 1
      simpa only [one_pow] using hxmod.pow (tower x j)
  have hdiff : 2 ∣ towerDiff x h := ((htower h).trans (htower (h + 1)).symm).dvd'
  have htwoEven : Even (2 : ℕ) := even_iff_two_dvd.mpr (dvd_refl 2)
  have hlte := padicValNat.pow_two_sub_one hx h2x (ne_of_gt (towerDiff_pos hx h))
    (even_iff_two_dvd.mpr hdiff)
  have hlteTwo := padicValNat.pow_two_sub_one (n := 2) hx h2x (by decide) htwoEven
  rw [padicValNat_self] at hlteTwo
  have hbound := padicValNat.pow_two_sub_one_ge (n := 2) hx h2x (by decide) htwoEven
  rw [padicValNat_towerDiff_succ_of_not_dvd Nat.prime_two hx h2x h]
  omega

private theorem eventually_towerDiff_valuation_step {q x : ℕ} (hq : q.Prime)
    (hx : 1 < x) (hqx : ¬ q ∣ x)
    (hstable : q ≠ 2 → ∃ H, ∀ h ≥ H,
      Nat.ModEq (q - 1) (tower x h) (tower x (h + 1))) :
    ∃ H : ℕ, ∀ h ≥ H, padicValNat q (towerDiff x (h + 1)) =
      padicValNat q (towerDiff x h) + localIncrement q x := by
  by_cases hq2 : q = 2
  · subst q
    refine ⟨0, fun h _ => ?_⟩
    simpa [localIncrement, localExponent, localOffset] using
      padicValNat_towerDiff_succ_two hx hqx h
  · obtain ⟨H, hH⟩ := hstable hq2
    refine ⟨H, fun h hh => ?_⟩
    simpa [localIncrement, localExponent, localOffset, hq2] using
      padicValNat_towerDiff_succ_odd hq hq2 hx hqx (hH h hh)

/-- When the prime divides the base, the tower factor supplies the entire valuation. -/
private theorem padicValNat_towerDiff_succ_of_dvd {q x : ℕ} (hq : q.Prime)
    (hx : 1 < x) (hqx : q ∣ x) (h : ℕ) :
    padicValNat q (towerDiff x (h + 1)) = tower x h * padicValNat q x := by
  letI : Fact q.Prime := ⟨hq⟩
  have hpow : q ∣ x ^ towerDiff x h := by
    simpa only [pow_one] using
      (pow_dvd_pow_of_dvd_of_le hqx (towerDiff_pos hx h) : q ^ 1 ∣ x ^ towerDiff x h)
  have hunit : ¬ q ∣ x ^ towerDiff x h - 1 := by
    intro hd
    have hone : Nat.ModEq q 1 (x ^ towerDiff x h) :=
      (Nat.modEq_iff_dvd' (one_lt_pow_towerDiff hx h).le).mpr hd
    have hdOne := Nat.modEq_zero_iff_dvd.mp (hone.trans hpow.modEq_zero_nat)
    exact hq.ne_one (Nat.dvd_one.mp hdOne)
  rw [padicValNat_towerDiff_succ hx h, padicValNat.eq_zero_of_not_dvd hunit, add_zero]
  exact padicValNat.pow x (tower x h)

/-! ## The squarefree radix minimum -/

open Filter

/-- The minimum increment over radix primes that do not divide the base. -/
private def IsMinimumIncrement (r x v : ℕ) : Prop :=
  (∃ q ∈ r.primeFactors, ¬ q ∣ x ∧ v = localIncrement q x) ∧
    ∀ q ∈ r.primeFactors, ¬ q ∣ x → v ≤ localIncrement q x

/-- Active sequences have eventual constant increments. Every other sequence eventually
dominates every affine function. The finite minimum then has the smallest active slope. -/
private theorem eventually_finset_min_affine {ι : Type*} (indices active : Finset ι)
    (hSubset : active ⊆ indices) (hIndices : indices.Nonempty) (hActive : active.Nonempty)
    (f : ι → ℕ → ℕ) (slope : ι → ℕ)
    (hStep : ∀ i ∈ active, ∃ H : ℕ, ∀ n ≥ H, f i (n + 1) = f i n + slope i)
    (hFast : ∀ i ∈ indices, i ∉ active → ∀ a b : ℕ,
      ∃ H : ℕ, ∀ n ≥ H, a + b * n ≤ f i n) :
    ∃ H A : ℕ, ∀ t : ℕ,
      (indices.image (fun i => f i (H + t))).min' (hIndices.image _) =
        A + (active.image slope).min' (hActive.image slope) * t := by
  classical
  have hEventually : ∀ᶠ n : ℕ in atTop, ∀ i ∈ active, f i (n + 1) = f i n + slope i :=
    (Filter.eventually_all_finset active).2 fun i hi => Filter.eventually_atTop.2 (hStep i hi)
  obtain ⟨H, hH⟩ := Filter.eventually_atTop.1 hEventually
  have hAffine (i : ι) (hi : i ∈ active) (t : ℕ) :
      f i (H + t) = f i H + slope i * t := by
    induction t with
    | zero => simp
    | succ t ih =>
      calc
        f i (H + (t + 1)) = f i (H + t) + slope i := by
          simpa only [Nat.add_assoc] using hH (H + t) (by omega) i hi
        _ = f i H + slope i * (t + 1) := by rw [ih, Nat.mul_succ, Nat.add_assoc]
  let c := (active.image slope).min' (hActive.image slope)
  let tied := active.filter (fun i => slope i = c)
  have hc : c ∈ active.image slope := Finset.min'_mem _ _
  obtain ⟨j, hj, hjSlope⟩ := Finset.mem_image.mp hc
  have hTied : tied.Nonempty := ⟨j, Finset.mem_filter.mpr ⟨hj, hjSlope⟩⟩
  have hInterceptMem : (tied.image (fun i => f i H)).min' (hTied.image _) ∈
      tied.image (fun i => f i H) := Finset.min'_mem _ _
  obtain ⟨i₀, hi₀, hi₀Intercept⟩ := Finset.mem_image.mp hInterceptMem
  obtain ⟨hi₀Active, hi₀Slope⟩ := Finset.mem_filter.mp hi₀
  have hIntercept (i : ι) (hi : i ∈ tied) : f i₀ H ≤ f i H := by
    rw [hi₀Intercept]
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem (fun j => f j H) hi)
  have hFastEventually : ∀ᶠ n : ℕ in atTop,
      ∀ i ∈ indices, i ∉ active → f i₀ H + c * n ≤ f i n := by
    apply (Filter.eventually_all_finset indices).2
    intro i hi
    by_cases hia : i ∈ active
    · exact Filter.Eventually.of_forall fun _ h => (h hia).elim
    · have hBound : ∀ᶠ n : ℕ in atTop, f i₀ H + c * n ≤ f i n :=
        Filter.eventually_atTop.2 (hFast i hi hia (f i₀ H) c)
      exact hBound.mono fun _ hn _ => hn
  obtain ⟨L, hL⟩ := Filter.eventually_atTop.1 hFastEventually
  let K := max (f i₀ H) L
  have hMin (t : ℕ) (ht : K ≤ t) :
      (indices.image (fun i => f i (H + t))).min' (hIndices.image _) = f i₀ H + c * t := by
    apply le_antisymm
    · calc
        _ ≤ f i₀ (H + t) :=
          Finset.min'_le _ _ (Finset.mem_image_of_mem (fun i => f i (H + t)) (hSubset hi₀Active))
        _ = f i₀ H + c * t := by rw [hAffine i₀ hi₀Active t, hi₀Slope]
    · apply (Finset.le_min'_iff _ _).2
      intro value hValue
      obtain ⟨i, hi, rfl⟩ := Finset.mem_image.mp hValue
      by_cases hia : i ∈ active
      · rw [hAffine i hia t]
        by_cases hiSlope : slope i = c
        · rw [hiSlope]
          exact Nat.add_le_add_right (hIntercept i (Finset.mem_filter.mpr ⟨hia, hiSlope⟩)) _
        · have hSlope : c ≤ slope i :=
            Finset.min'_le _ _ (Finset.mem_image_of_mem slope hia)
          have hStrict : c + 1 ≤ slope i := by omega
          have hSmall : f i₀ H ≤ t := (le_max_left (f i₀ H) L).trans ht
          calc
            f i₀ H + c * t ≤ (c + 1) * t := by
              rw [Nat.add_mul, one_mul]
              omega
            _ ≤ slope i * t := Nat.mul_le_mul_right t hStrict
            _ ≤ f i H + slope i * t := by omega
      · have hLarge : L ≤ H + t := by
          have hLt : L ≤ t := (le_max_right (f i₀ H) L).trans ht
          omega
        calc
          f i₀ H + c * t ≤ f i₀ H + c * (H + t) :=
            Nat.add_le_add_left (Nat.mul_le_mul_left c (by omega)) _
          _ ≤ f i (H + t) := hL (H + t) hLarge i hi hia
  refine ⟨H + K, f i₀ H + c * K, fun t => ?_⟩
  simpa only [c, Nat.add_assoc, Nat.mul_add] using hMin (K + t) (by omega)

/-- Divisibility by a squarefree radix power is a common lower bound on its prime valuations. -/
private theorem squarefree_pow_dvd_iff {r d : ℕ} (hr : Squarefree r) (hd : d ≠ 0) (k : ℕ) :
    r ^ k ∣ d ↔ ∀ q ∈ r.primeFactors, k ≤ padicValNat q d := by
  rw [← Nat.factorization_le_iff_dvd (pow_ne_zero k hr.ne_zero) hd,
    Nat.factorization_pow, Finsupp.le_def]
  have hFactor (q : ℕ) (hq : q ∈ r.primeFactors) : (k • r.factorization) q = k := by
    rw [Finsupp.smul_apply, Nat.factorization_eq_one_of_squarefree hr
      (Nat.prime_of_mem_primeFactors hq) (Nat.dvd_of_mem_primeFactors hq)]
    simp only [Nat.nsmul_eq_mul, Nat.mul_one]
  constructor
  · intro h q hq
    simpa only [hFactor q hq, Nat.factorization_def d (Nat.prime_of_mem_primeFactors hq)]
      using h q
  · intro h q
    by_cases hq : q ∈ r.primeFactors
    · rw [hFactor q hq, Nat.factorization_def d (Nat.prime_of_mem_primeFactors hq)]
      exact h q hq
    · have hZero : r.factorization q = 0 := Finsupp.notMem_support_iff.mp
        (by simpa only [Nat.support_factorization] using hq)
      simp [Finsupp.smul_apply, hZero]

private theorem padicValNat_squarefree_eq_min {r d : ℕ} (hr : Squarefree r) (hr₁ : 1 < r)
    (hd : d ≠ 0) :
    padicValNat r d =
      (r.primeFactors.image (fun q => padicValNat q d)).min'
        ((Nat.nonempty_primeFactors.mpr hr₁).image _) := by
  have hBound (k : ℕ) :
      k ≤ padicValNat r d ↔
        k ≤ (r.primeFactors.image (fun q => padicValNat q d)).min'
          ((Nat.nonempty_primeFactors.mpr hr₁).image _) := by
    rw [← padicValNat_dvd_iff_le_of_ne_one (ne_of_gt hr₁) hd, squarefree_pow_dvd_iff hr hd,
      Finset.le_min'_iff]
    constructor
    · intro h v hv
      obtain ⟨q, hq, rfl⟩ := Finset.mem_image.mp hv
      exact h q hq
    · intro h q hq
      exact h _ (Finset.mem_image_of_mem _ hq)
  exact le_antisymm ((hBound _).mp le_rfl) ((hBound _).mpr le_rfl)

/-- Radix primes at which the tower base is a unit. -/
private def unitPrimes (r x : ℕ) : Finset ℕ := r.primeFactors.filter (fun q => ¬ q ∣ x)

private theorem mem_unitPrimes {q r x : ℕ} : q ∈ unitPrimes r x ↔
    q ∈ r.primeFactors ∧ ¬ q ∣ x :=
  Finset.mem_filter

private theorem unitPrimes_nonempty {r x : ℕ} (hr : Squarefree r) (hx : x ≠ 0) (hrx : ¬ r ∣ x) :
    (unitPrimes r x).Nonempty := by
  by_contra hEmpty
  apply hrx
  have hAll (q : ℕ) (hq : q ∈ r.primeFactors) : 1 ≤ padicValNat q x := by
    have hqx : q ∣ x := by
      by_contra hqx
      exact hEmpty ⟨q, mem_unitPrimes.mpr ⟨hq, hqx⟩⟩
    exact (padicValNat_dvd_iff_le_of_ne_one (Nat.prime_of_mem_primeFactors hq).ne_one hx).1
      (by simpa only [pow_one] using hqx)
  simpa only [pow_one] using (squarefree_pow_dvd_iff hr hx 1).2 hAll

private theorem two_mul_tower_le_succ {x : ℕ} (hx : 1 < x) (h : ℕ) :
    2 * tower x h ≤ tower x (h + 1) := by
  change 2 * tower x h ≤ x ^ tower x h
  exact (Nat.mul_le_mul_right (tower x h) (by omega : 2 ≤ x)).trans
    (Nat.mul_le_pow (ne_of_gt hx) _)

private theorem sq_le_tower {x : ℕ} (hx : 1 < x) (t : ℕ) : t * t ≤ tower x (t + 2) := by
  induction t with
  | zero => simp
  | succ t ih =>
    have hLinear : 2 * t + 1 ≤ tower x (t + 2) := by
      have hHeight := height_lt_tower hx (t + 1)
      have hDouble := two_mul_tower_le_succ hx (t + 1)
      rw [show t + 1 + 1 = t + 2 by rfl] at hDouble
      omega
    calc
      (t + 1) * (t + 1) = t * t + (2 * t + 1) := by
        simp only [Nat.add_mul, Nat.mul_add, Nat.mul_one, Nat.one_mul, two_mul] <;> omega
      _ ≤ tower x (t + 2) + tower x (t + 2) := Nat.add_le_add ih hLinear
      _ ≤ tower x ((t + 1) + 2) := by
        simpa only [two_mul] using two_mul_tower_le_succ hx (t + 2)

/-- At any prime dividing the base, the valuation eventually dominates each affine line. -/
private theorem eventually_affine_le_towerDiff_valuation_of_dvd {q x : ℕ} (hq : q.Prime)
    (hx : 1 < x) (hqx : q ∣ x) (a b : ℕ) :
    ∃ H : ℕ, ∀ h ≥ H, a + b * h ≤ padicValNat q (towerDiff x h) := by
  have hx₀ : x ≠ 0 := by omega
  have hVal : 1 ≤ padicValNat q x :=
    (padicValNat_dvd_iff_le_of_ne_one hq.ne_one hx₀).1 (by simpa only [pow_one] using hqx)
  let K := max (a + b * 3) (b + 1)
  refine ⟨K + 3, fun h hh => ?_⟩
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, h = t + 3 := ⟨h - 3, by omega⟩
  have hKt : K ≤ t := by omega
  calc
    a + b * (t + 3) = b * t + (a + b * 3) := by
      rw [Nat.mul_add]
      omega
    _ ≤ b * t + t := Nat.add_le_add_left ((le_max_left (a + b * 3) (b + 1)).trans hKt) _
    _ = (b + 1) * t := by rw [Nat.add_mul, one_mul]
    _ ≤ t * t := Nat.mul_le_mul_right t ((le_max_right (a + b * 3) (b + 1)).trans hKt)
    _ ≤ tower x (t + 2) := sq_le_tower hx t
    _ ≤ tower x (t + 2) * padicValNat q x := by
      simpa only [Nat.mul_one] using Nat.mul_le_mul_left (tower x (t + 2)) hVal
    _ = padicValNat q (towerDiff x (t + 3)) :=
      (padicValNat_towerDiff_succ_of_dvd hq hx hqx (t + 2)).symm

private theorem eventually_towerDiff_min_affine {r x : ℕ} (hr₁ : 1 < r) (hx : 1 < x)
    (hUnit : (unitPrimes r x).Nonempty) :
    ∃ H A : ℕ, ∀ t : ℕ,
      (r.primeFactors.image (fun q => padicValNat q (towerDiff x (H + t)))).min'
          ((Nat.nonempty_primeFactors.mpr hr₁).image _) =
        A + ((unitPrimes r x).image (fun q => localIncrement q x)).min' (hUnit.image _) * t := by
  refine eventually_finset_min_affine r.primeFactors (unitPrimes r x) ?_
    (Nat.nonempty_primeFactors.mpr hr₁) hUnit (fun q h => padicValNat q (towerDiff x h))
    (fun q => localIncrement q x) ?_ ?_
  · intro q hq
    exact (mem_unitPrimes.mp hq).1
  · intro q hq
    obtain ⟨hqr, hqx⟩ := mem_unitPrimes.mp hq
    have hPrime := Nat.prime_of_mem_primeFactors hqr
    apply eventually_towerDiff_valuation_step hPrime hx hqx
    intro _
    obtain ⟨H, hH⟩ := eventually_tower_modEq_succ hx
      (Nat.sub_pos_of_lt hPrime.one_lt)
    exact ⟨H, hH⟩
  · intro q hqr hq a b
    have hqx : q ∣ x := by
      by_contra hqx
      exact hq (mem_unitPrimes.mpr ⟨hqr, hqx⟩)
    exact eventually_affine_le_towerDiff_valuation_of_dvd (Nat.prime_of_mem_primeFactors hqr)
      hx hqx a b

private theorem eventually_squarefree_towerDiff_affine {r x : ℕ} (hr : Squarefree r) (hr₁ : 1 < r)
    (hx : 1 < x) (hrx : ¬ r ∣ x) :
    ∃ H A : ℕ, ∀ t : ℕ,
      padicValNat r (towerDiff x (H + t)) =
        A + ((unitPrimes r x).image (fun q => localIncrement q x)).min'
          ((unitPrimes_nonempty hr (by omega) hrx).image _) * t := by
  obtain ⟨H, A, hA⟩ := eventually_towerDiff_min_affine hr₁ hx
    (unitPrimes_nonempty hr (by omega) hrx)
  exact ⟨H, A, fun t =>
    (padicValNat_squarefree_eq_min hr hr₁ (ne_of_gt (towerDiff_pos hx (H + t)))).trans (hA t)⟩

/-- The squarefree speed supplies the minimum-increment predicate used by the product bound. -/
private theorem eventually_squarefree_towerDiff_speed {r x : ℕ} (hr : Squarefree r) (hr₁ : 1 < r)
    (hx : 1 < x) (hrx : ¬ r ∣ x) :
    ∃ v : ℕ, IsMinimumIncrement r x v ∧
      ∃ H : ℕ, ∀ h ≥ H,
        (padicValNat r (towerDiff x (h + 1)) : ℤ) - (padicValNat r (towerDiff x h) : ℤ) =
          (v : ℤ) := by
  have hUnits := unitPrimes_nonempty hr (by omega) hrx
  let increments := (unitPrimes r x).image (fun q => localIncrement q x)
  let v := increments.min' (hUnits.image _)
  have hMinimum : IsMinimumIncrement r x v := by
    have hv : v ∈ (unitPrimes r x).image (fun q => localIncrement q x) := Finset.min'_mem _ _
    obtain ⟨q, hq, hqv⟩ := Finset.mem_image.mp hv
    obtain ⟨hqr, hqx⟩ := mem_unitPrimes.mp hq
    refine ⟨⟨q, hqr, hqx, hqv.symm⟩, fun p hpr hpx => ?_⟩
    have hp : p ∈ unitPrimes r x := mem_unitPrimes.mpr ⟨hpr, hpx⟩
    exact Finset.min'_le _ _ (Finset.mem_image_of_mem (fun q => localIncrement q x) hp)
  obtain ⟨H, A, hA⟩ := eventually_squarefree_towerDiff_affine hr hr₁ hx hrx
  change ∀ t : ℕ, padicValNat r (towerDiff x (H + t)) = A + v * t at hA
  refine ⟨v, hMinimum, H, fun h hh => ?_⟩
  obtain ⟨t, rfl⟩ : ∃ t : ℕ, h = H + t := ⟨h - H, by omega⟩
  have hNext : padicValNat r (towerDiff x (H + t + 1)) = A + v * t + v := by
    simpa only [Nat.add_assoc, Nat.mul_succ] using hA (t + 1)
  have hNow := hA t
  omega

/-! ## The prime-factor bound -/

open scoped BigOperators

private theorem localExponent_ne_zero {q : ℕ} (hq : q.Prime) : localExponent q ≠ 0 := by
  have hq₂ := hq.two_le
  unfold localExponent
  split <;> omega

private theorem localIncrement_ge_of_primeFactors {q x k : ℕ} (hq : q.Prime) (hx : 1 < x)
    (h : ∀ p ∈ x.primeFactors, k ≤ localIncrement q p) :
    k ≤ localIncrement q x := by
  by_cases hk : k = 0
  · simpa only [hk] using Nat.zero_le (localIncrement q x)
  have hx₀ : x ≠ 0 := by omega
  have he := localExponent_ne_zero hq
  have congruences (p : ℕ) (hp : p ∈ x.primeFactors) :
      Nat.ModEq (q ^ (k + localOffset q))
        ((p ^ localExponent q) ^ x.factorization p) 1 := by
    have hpPow := Nat.one_lt_pow he (Nat.prime_of_mem_primeFactors hp).one_lt
    have hpVal := h p hp
    unfold localIncrement at hpVal
    have hpThreshold : k + localOffset q ≤ padicValNat q (p ^ localExponent q - 1) := by omega
    have hpDvd :=
      (padicValNat_dvd_iff_le_of_ne_one hq.ne_one (Nat.sub_ne_zero_of_lt hpPow)).mpr
        hpThreshold
    have hpCong := (Nat.modEq_iff_dvd' hpPow.le).mpr hpDvd
    simpa only [one_pow] using hpCong.symm.pow (x.factorization p)
  have productEq :
      (∏ p ∈ x.primeFactors, (p ^ localExponent q) ^ x.factorization p) =
        x ^ localExponent q := calc
    _ = ∏ p ∈ x.primeFactors, (p ^ x.factorization p) ^ localExponent q :=
      Finset.prod_congr rfl (fun p _ => pow_right_comm p _ _)
    _ = (∏ p ∈ x.primeFactors, p ^ x.factorization p) ^ localExponent q :=
      Finset.prod_pow _ _ _
    _ = _ := congrArg (fun n : ℕ => n ^ localExponent q)
      (Nat.prod_primeFactors_pow_factorization hx₀).symm
  have hprod := Nat.ModEq.prod_one congruences
  rw [productEq] at hprod
  have hxPow := Nat.one_lt_pow he hx
  have hxThreshold :=
    (padicValNat_dvd_iff_le_of_ne_one hq.ne_one (Nat.sub_ne_zero_of_lt hxPow)).mp
      hprod.symm.dvd'
  unfold localIncrement
  omega

private theorem squarefreeProductBound {r x v : ℕ} {w : ℕ → ℕ} (hx : 1 < x)
    (hbase : IsMinimumIncrement r x v)
    (hfactors : ∀ p ∈ x.primeFactors, IsMinimumIncrement r p (w p)) :
    ∃ p ∈ x.primeFactors, (∀ j ∈ x.primeFactors, w p ≤ w j) ∧ w p ≤ v := by
  have hs := (Nat.nonempty_primeFactors.mpr hx).image w
  obtain ⟨p, hp, hpMin⟩ := Finset.mem_image.mp (Finset.min'_mem _ hs)
  have hmin j (hj : j ∈ x.primeFactors) : w p ≤ w j :=
    hpMin.le.trans (Finset.min'_le _ _ (Finset.mem_image_of_mem w hj))
  obtain ⟨q, hqr, hqx, hv⟩ := hbase.1
  refine ⟨p, hp, hmin, ?_⟩
  rw [hv]
  apply localIncrement_ge_of_primeFactors (Nat.prime_of_mem_primeFactors hqr) hx
  exact fun j hj => (hmin j hj).trans
    ((hfactors j hj).2 q hqr (fun hqj => hqx (hqj.trans (Nat.dvd_of_mem_primeFactors hj))))

/-! ## The exact congruence-speed statement -/

private theorem hyperoperation_four_eq_tower (a h : ℕ) :
    hyperoperation 4 a h = tower a h := by
  induction h with
  | zero =>
    change hyperoperation 4 a 0 = 1
    exact hyperoperation_ge_three_eq_one 1 a
  | succ h ih =>
    change hyperoperation 4 a (h + 1) = a ^ tower a h
    rw [hyperoperation_recursion 3, hyperoperation_three, ih]

private theorem exactCongruence_iff_valuation {r a : ℕ}
    (hr : 1 < r) (ha : 1 < a) (h n : ℕ) :
    (Nat.ModEq (r ^ n) (hyperoperation 4 a h) (hyperoperation 4 a (h + 1)) ∧
      ¬ Nat.ModEq (r ^ (n + 1)) (hyperoperation 4 a h) (hyperoperation 4 a (h + 1))) ↔
      padicValNat r (towerDiff a h) = n := by
  have hPositive := towerDiff_pos ha h
  have hIncreasing : tower a h ≤ tower a (h + 1) := by
    unfold towerDiff at hPositive
    omega
  have hCongruence (k : ℕ) :
      Nat.ModEq (r ^ k) (hyperoperation 4 a h) (hyperoperation 4 a (h + 1)) ↔
        k ≤ padicValNat r (towerDiff a h) := by
    simp only [hyperoperation_four_eq_tower]
    exact (Nat.modEq_iff_dvd' hIncreasing).trans
      (padicValNat_dvd_iff_le_of_ne_one (ne_of_gt hr) (ne_of_gt hPositive))
  rw [hCongruence n, hCongruence (n + 1)]
  omega

/-- Journal height `h + 1` uses the tower differences starting at `h` and `h + 1`. -/
private theorem isSpeedAt_succ_iff {r a h v : ℕ} (hr : 1 < r) (ha : 1 < a) :
    IsSpeedAt r a (h + 1) v ↔
      (padicValNat r (towerDiff a (h + 1)) : ℤ) - (padicValNat r (towerDiff a h) : ℤ) =
        (v : ℤ) := by
  unfold IsSpeedAt
  rw [show h + 1 - 1 = h by omega]
  constructor
  · rintro ⟨_, n, hBefore, hBeforeNext, hAfter, hAfterNext⟩
    have hNow := (exactCongruence_iff_valuation hr ha h n).mp ⟨hBefore, hBeforeNext⟩
    have hNext :=
      (exactCongruence_iff_valuation hr ha (h + 1) (n + v)).mp ⟨hAfter, hAfterNext⟩
    omega
  · intro hSpeed
    let n := padicValNat r (towerDiff a h)
    have hNext : padicValNat r (towerDiff a (h + 1)) = n + v := by
      dsimp only [n]
      omega
    obtain ⟨hBefore, hBeforeNext⟩ := (exactCongruence_iff_valuation hr ha h n).mpr rfl
    obtain ⟨hAfter, hAfterNext⟩ :=
      (exactCongruence_iff_valuation hr ha (h + 1) (n + v)).mpr hNext
    exact ⟨by omega, n, hBefore, hBeforeNext, hAfter, hAfterNext⟩

/-- Adjacent-valuation cutoffs `H` and positive source cutoffs `B` translate
by `B = H + 1` and `H = B - 1`. -/
private theorem isConstantSpeed_iff_eventually {r a v : ℕ} (hr : 1 < r) (ha : 1 < a) :
    IsConstantSpeed r a v ↔
      ∃ H : ℕ, ∀ h ≥ H,
        (padicValNat r (towerDiff a (h + 1)) : ℤ) - (padicValNat r (towerDiff a h) : ℤ) =
          (v : ℤ) := by
  constructor
  · rintro ⟨B, hB, hTail⟩
    exact ⟨B - 1, fun h hh => (isSpeedAt_succ_iff hr ha).mp (hTail (h + 1) (by omega))⟩
  · rintro ⟨H, hTail⟩
    refine ⟨H + 1, by omega, fun b hb => ?_⟩
    obtain ⟨h, rfl⟩ : ∃ h : ℕ, b = h + 1 := ⟨b - 1, by omega⟩
    exact (isSpeedAt_succ_iff hr ha).mpr (hTail h (by omega))

private theorem constantSpeed_unique {r a v w : ℕ} (hr : 1 < r) (ha : 1 < a)
    (hv : IsConstantSpeed r a v) (hw : IsConstantSpeed r a w) : v = w := by
  obtain ⟨H, hH⟩ := (isConstantSpeed_iff_eventually hr ha).mp hv
  obtain ⟨K, hK⟩ := (isConstantSpeed_iff_eventually hr ha).mp hw
  have hv' := hH (max H K) (le_max_left H K)
  have hw' := hK (max H K) (le_max_right H K)
  omega

/-- The minimum over radix primes coprime to the base gives the natural slope
of the radix valuation, hence its integer adjacent difference. -/
private theorem squarefree_constantSpeed {r a : ℕ} (hr : 1 < r) (hs : Squarefree r)
    (ha : 1 < a) (hra : ¬ r ∣ a) :
    ∃ v : ℕ, IsMinimumIncrement r a v ∧ IsConstantSpeed r a v := by
  obtain ⟨v, hMinimum, hTail⟩ := eventually_squarefree_towerDiff_speed hs hr ha hra
  exact ⟨v, hMinimum, (isConstantSpeed_iff_eventually hr ha).mpr hTail⟩

/-- Ripà–Di Pietro, equation (3.4), for every composite squarefree radix. -/
theorem result : claim := by
  intro r hr hs hrComposite a ha hra
  obtain ⟨v, hvMinimum, hvSpeed⟩ := squarefree_constantSpeed hr hs ha hra
  have factorSpeed (p : ℕ) (hp : p ∈ a.primeFactors) :
      ∃ u : ℕ, IsMinimumIncrement r p u ∧ IsConstantSpeed r p u := by
    have hpPrime := Nat.prime_of_mem_primeFactors hp
    have hrp : ¬ r ∣ p := by
      intro hDvd
      rcases (Nat.dvd_prime hpPrime).mp hDvd with hOne | hPrime
      · exact (ne_of_gt hr) hOne
      · apply hrComposite
        simpa only [hPrime] using hpPrime
    exact squarefree_constantSpeed hr hs hpPrime.one_lt hrp
  classical
  let w (p : ℕ) : ℕ :=
    if hp : p ∈ a.primeFactors then Classical.choose (factorSpeed p hp) else 0
  have hw (p : ℕ) (hp : p ∈ a.primeFactors) :
      IsMinimumIncrement r p (w p) ∧ IsConstantSpeed r p (w p) := by
    simpa only [w, dite_eq_left hp] using Classical.choose_spec (factorSpeed p hp)
  refine ⟨⟨v, w, hvSpeed, fun p hp => (hw p hp).2⟩, ?_⟩
  intro v' w' hSpeeds
  have hv' : v' = v := constantSpeed_unique hr ha hSpeeds.1 hvSpeed
  have hw' (p : ℕ) (hp : p ∈ a.primeFactors) : w' p = w p :=
    constantSpeed_unique hr (Nat.prime_of_mem_primeFactors hp).one_lt
      (hSpeeds.2 p hp) (hw p hp).2
  apply squarefreeProductBound (r := r) ha
  · rw [hv']
    exact hvMinimum
  · intro p hp
    rw [hw' p hp]
    exact (hw p hp).1

end D5.S3.Arith.Tetration.RipaDiPietroSquarefreeTetrationInequality
