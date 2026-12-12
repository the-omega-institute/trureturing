/- GID: D5/S3/Arith/Abundancy/BeriZelinskyQuestion5
   generality: I
   mirror-B: D5/B/S3/Arith/Abundancy/BeriZelinskyQuestion5
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: kind=checker; basis=terminal=gid:D5/S3/Arith/Abundancy/BeriZelinskyQuestion5.ks_lt_a; instance=D5/S3/Arith/Abundancy/BeriZelinskyQuestion5.entriesPass
   digest: Strict separation of the Norton and Kalita–Sakia thresholds at every index. -/

import D5.S3.Arith.Abundancy.BeriZelinskyQuestion6
import Mathlib.NumberTheory.PrimeCounting
import Mathlib.Tactic

/-!
Question 5 of Beri and Zelinsky, *On near superperfect numbers,
the Goormaghtigh conjecture, and Mertens’ theorem*, arXiv:2505.08160v2.
https://arxiv.org/html/2505.08160v2#Thmtheorem5

The finite check uses directed integer rounding for the 18 starting primes
below 64. For larger primes, a residue-class count and Cauchy–Schwarz bound
the total logarithmic perturbation below by more than the last KS increment.
The definitions start at the zero-based prime index `n - 1`, so both 0 and 1
start at 2.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset
open scoped BigOperators
open D5.S3.Arith.Abundancy.BeriZelinskyQuestion6
  (KS a ksFactor ksProduct nortonProduct perturbation
    aAlpha_spec eulerFactor_gt_one KS_spec ks_crossing_excess ksFactor_log
    log_ksProduct log_nortonProduct nortonProduct_pos)
open D5.S3.Arith.OmegaGreedyPermutation (prime)
open D5.S3.Arith.Robin.GoldenResidualFive (eulerFactor)

namespace D5.S3.Arith.Abundancy.BeriZelinskyQuestion5

private theorem prime_strictMono : StrictMono prime :=
  Nat.nth_strictMono Nat.infinite_setOfPred_prime

private theorem nortonProduct_monotone (n : ℕ) : Monotone (nortonProduct n) := by
  intro j k hjk
  apply Finset.prod_le_prod_of_subset_of_one_le₀
  · intro i hi
    obtain ⟨hstart, hend⟩ := mem_Ico.mp hi
    exact mem_Ico.mpr ⟨hstart, hend.trans_le (Nat.add_le_add_left hjk _)⟩
  · intro i _
    exact zero_le_one.trans (eulerFactor_gt_one (Nat.prime_nth_prime i)).le
  · intro i _ _
    exact (eulerFactor_gt_one (Nat.prime_nth_prime i)).le

private theorem lt_a_of_nortonProduct_le {n k : ℕ} (hN : nortonProduct n k ≤ 2) :
    k < a n := by
  apply lt_of_not_ge
  intro h
  exact (aAlpha_spec 2 n).2.not_ge
    ((nortonProduct_monotone n h).trans hN)

/-- The indexed block lists each prime in the closed endpoint interval once. -/
private theorem prod_primes_Icc_eq_block (f : ℕ → ℝ) {n k P X : ℕ} (hk : 0 < k)
    (hP : P = prime (n - 1)) (hX : X = prime (n - 1 + k - 1)) :
    (∏ q ∈ (Icc P X).filter Nat.Prime, f q) =
      ∏ i ∈ Ico (n - 1) (n - 1 + k), f (prime i) := by
  classical
  have himage : (Ico (n - 1) (n - 1 + k)).image prime =
      (Icc P X).filter Nat.Prime := by
    ext q
    simp only [mem_image, mem_Ico, mem_filter, mem_Icc]
    constructor
    · rintro ⟨i, ⟨hi₁, hi₂⟩, rfl⟩
      refine ⟨⟨?_, ?_⟩, Nat.prime_nth_prime i⟩
      · rw [hP]
        exact prime_strictMono.monotone hi₁
      · rw [hX]
        exact prime_strictMono.monotone (by omega)
    · rintro ⟨⟨hlo, hhi⟩, hq⟩
      have hq' : prime (Nat.count Nat.Prime q) = q := Nat.nth_count hq
      rw [hP, ← hq'] at hlo
      rw [hX, ← hq'] at hhi
      have hi₁ := prime_strictMono.le_iff_le.mp hlo
      have hi₂ := prime_strictMono.le_iff_le.mp hhi
      exact ⟨Nat.count Nat.Prime q, ⟨hi₁, by omega⟩, hq'⟩
  rw [← himage]
  exact Finset.prod_image prime_strictMono.injective.injOn

private def scale : Nat := 2^64

-- The largest possible trial divisor for n ≤ 6000 is 77.
private def trialPrime (n : Nat) : Bool :=
  decide (2 ≤ n) && (List.range 76).all (fun i =>
    let d := i + 2
    decide (n < d * d) || decide (n % d ≠ 0))

private def primesIn (P X : Nat) : List Nat :=
  ((List.range (X + 1 - P)).map (fun i => P + i)).filter trialPrime

-- Each accumulator represents a product multiplied by scale.
private def upperProduct (ps : List Nat) : Nat :=
  ps.foldl (fun upper p =>
    let d := p - 1
    (upper * p + (d - 1)) / d) scale

private def lowerProduct (ps : List Nat) : Nat :=
  ps.foldl (fun lower p =>
    lower * (p^3 + p - 1) / (p^2 * (p - 1))) scale

private def check (P X : Nat) : Bool :=
  let ps := primesIn P X
  let upper := upperProduct ps
  decide (2 ≤ P ∧ P ≤ X ∧ X ≤ 6000) &&
    (if P == 2 && X == 2 then upper == 2 * scale else decide (upper < 2 * scale)) &&
    decide (2 * scale < lowerProduct ps)

private def entries : List (Nat × Nat) :=
  [(2, 2), (3, 5), (5, 19), (7, 47),
   (11, 107), (13, 191), (17, 307), (19, 443),
   (23, 643), (29, 877), (31, 1117), (37, 1453),
   (41, 1783), (43, 2161), (47, 2647), (53, 3137),
   (59, 3671), (61, 4231)]

section

set_option maxRecDepth 20000
set_option maxHeartbeats 0

private theorem row2 : check 2 2 = true := by decide
private theorem row3 : check 3 5 = true := by decide
private theorem row5 : check 5 19 = true := by decide
private theorem row7 : check 7 47 = true := by decide
private theorem row11 : check 11 107 = true := by decide
private theorem row13 : check 13 191 = true := by decide
private theorem row17 : check 17 307 = true := by decide
private theorem row19 : check 19 443 = true := by decide
private theorem row23 : check 23 643 = true := by decide
private theorem row29 : check 29 877 = true := by decide
private theorem row31 : check 31 1117 = true := by decide
private theorem row37 : check 37 1453 = true := by decide
private theorem row41 : check 41 1783 = true := by decide
private theorem row43 : check 43 2161 = true := by decide
private theorem row47 : check 47 2647 = true := by decide
private theorem row53 : check 53 3137 = true := by decide
private theorem row59 : check 59 3671 = true := by decide
private theorem row61 : check 61 4231 = true := by decide

private theorem entriesPass : entries.all (fun (p, x) => check p x) = true := by
  simp only [entries, List.all_cons, List.all_nil, row2, row3, row5, row7, row11, row13, row17, row19, row23,
    row29, row31, row37, row41, row43, row47, row53, row59, row61, Bool.true_and]

end

private theorem floor_le_ratio (n d : Nat) (hd : 0 < d) :
    (↑(n / d) : ℚ) ≤ (n : ℚ) / d := by
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  apply (le_div_iff₀ hd').2
  exact_mod_cast Nat.div_mul_le_self n d

private theorem ratio_le_ceil (n d : Nat) (hd : 0 < d) :
    (n : ℚ) / d ≤ (↑((n + (d - 1)) / d) : ℚ) := by
  have h : n ≤ (n + (d - 1)) / d * d := by
    apply Nat.le_of_not_gt
    intro hlt
    have hlt' := (Nat.div_lt_iff_lt_mul hd).1
      (show (n + (d - 1)) / d < (n + (d - 1)) / d + 1 by omega)
    rw [Nat.add_mul, Nat.one_mul] at hlt'
    omega
  have hd' : (0 : ℚ) < d := by exact_mod_cast hd
  apply (div_le_iff₀ hd').2
  exact_mod_cast h

private def upperFactor (p : Nat) : ℚ := (p : ℚ) / ((p : ℚ) - 1)

private def lowerFactor (p : Nat) : ℚ :=
  ((p : ℚ)^3 + p - 1) / ((p : ℚ)^2 * ((p : ℚ) - 1))

private theorem upperFactor_eq (p : Nat) (hp : 2 ≤ p) :
    upperFactor p = (p : ℚ) / ((p - 1 : Nat) : ℚ) := by
  rw [upperFactor, Nat.cast_sub (show 1 ≤ p by omega), Nat.cast_one]

private theorem lowerFactor_eq (p : Nat) (hp : 2 ≤ p) :
    lowerFactor p =
      ((p^3 + p - 1 : Nat) : ℚ) / ((p^2 * (p - 1) : Nat) : ℚ) := by
  have hn : 1 ≤ p^3 + p := by omega
  rw [lowerFactor, Nat.cast_sub hn, Nat.cast_add, Nat.cast_mul,
    Nat.cast_sub (show 1 ≤ p by omega)]
  simp only [Nat.cast_pow, Nat.cast_one]

private theorem lowerDen_pos (p : Nat) (hp : 2 ≤ p) :
    0 < p^2 * (p - 1) :=
  Nat.mul_pos (pow_pos (show 0 < p by omega) _) (by omega)

private theorem upperFold (ps : List Nat) (hps : ∀ p ∈ ps, 2 ≤ p)
    (a : Nat) (x : ℚ) (hx : x ≤ a) :
    x * (ps.map upperFactor).prod ≤
      (↑(ps.foldl (fun u p => (u * p + (p - 1 - 1)) / (p - 1)) a) : ℚ) := by
  induction ps generalizing a x with
  | nil => simpa using hx
  | cons p ps ih =>
    have hp := hps p (by simp)
    have htail : ∀ q ∈ ps, 2 ≤ q := fun q hq => hps q (by simp [hq])
    have hd : 0 < p - 1 := by omega
    have hrow : x * upperFactor p ≤
        (↑((a * p + (p - 1 - 1)) / (p - 1)) : ℚ) := by
      rw [upperFactor_eq p hp]
      calc
        x * ((p : ℚ) / ((p - 1 : Nat) : ℚ)) ≤
            (a : ℚ) * ((p : ℚ) / ((p - 1 : Nat) : ℚ)) :=
          mul_le_mul_of_nonneg_right hx (by positivity)
        _ = ((a * p : Nat) : ℚ) / ((p - 1 : Nat) : ℚ) := by
          rw [Nat.cast_mul, mul_div_assoc]
        _ ≤ _ := ratio_le_ceil (a * p) (p - 1) hd
    simpa only [List.map_cons, List.prod_cons, List.foldl_cons, mul_assoc] using
      (ih htail _ _ hrow)

private theorem lowerFold (ps : List Nat) (hps : ∀ p ∈ ps, 2 ≤ p)
    (a : Nat) (x : ℚ) (hx : (a : ℚ) ≤ x) :
    (↑(ps.foldl (fun l p => l * (p^3 + p - 1) / (p^2 * (p - 1))) a) : ℚ) ≤
      x * (ps.map lowerFactor).prod := by
  induction ps generalizing a x with
  | nil => simpa using hx
  | cons p ps ih =>
    have hp := hps p (by simp)
    have htail : ∀ q ∈ ps, 2 ≤ q := fun q hq => hps q (by simp [hq])
    have hrow : ((a * (p^3 + p - 1) / (p^2 * (p - 1)) : Nat) : ℚ) ≤
        x * lowerFactor p := by
      rw [lowerFactor_eq p hp]
      calc
        _ ≤ ((a * (p^3 + p - 1) : Nat) : ℚ) / ((p^2 * (p - 1) : Nat) : ℚ) :=
          floor_le_ratio _ _ (lowerDen_pos p hp)
        _ = (a : ℚ) *
              (((p^3 + p - 1 : Nat) : ℚ) / ((p^2 * (p - 1) : Nat) : ℚ)) := by
          rw [Nat.cast_mul, mul_div_assoc]
        _ ≤ _ := mul_le_mul_of_nonneg_right hx (by positivity)
    simpa only [List.map_cons, List.prod_cons, List.foldl_cons, mul_assoc] using
      (ih htail _ _ hrow)

/-- The exact Norton products lie on the directed sides of their fixed-point bounds. -/
private theorem sourceFactorBounds (ps : List Nat) (hps : ∀ p ∈ ps, 2 ≤ p) :
    (lowerProduct ps : ℚ) / (scale : ℚ) ≤ (ps.map lowerFactor).prod ∧
    (ps.map upperFactor).prod ≤ (upperProduct ps : ℚ) / (scale : ℚ) := by
  have hs : (0 : ℚ) < (scale : ℚ) := by
    exact_mod_cast (show 0 < scale by unfold scale; decide)
  constructor
  · apply (div_le_iff₀ hs).2
    rw [mul_comm ((ps.map lowerFactor).prod) (scale : ℚ)]
    exact lowerFold ps hps scale (scale : ℚ) le_rfl
  · apply (le_div_iff₀ hs).2
    rw [mul_comm ((ps.map upperFactor).prod) (scale : ℚ)]
    exact upperFold ps hps scale (scale : ℚ) le_rfl

private theorem trialPrime_spec (q : Nat) :
    trialPrime q = true ↔
      2 ≤ q ∧ ∀ i : Nat, i < 76 → q < (i + 2) * (i + 2) ∨ q % (i + 2) ≠ 0 := by
  simp [trialPrime, List.all_eq_true]

private theorem trialPrime_eq_true_iff {q : Nat} (hq : q ≤ 6000) :
    trialPrime q = true ↔ q.Prime := by
  rw [trialPrime_spec]
  constructor
  · rintro ⟨hq₂, trials⟩
    by_contra hn
    let d := q.minFac
    have hd₂ : 2 ≤ d := (Nat.minFac_prime (show q ≠ 1 by omega)).two_le
    have hdvd : d ∣ q := Nat.minFac_dvd q
    have hsq : d * d ≤ q := by
      simpa only [pow_two] using Nat.minFac_sq_le_self (show 0 < q by omega) hn
    have hd₇₈ : d < 78 := by
      by_contra h
      have hbound : 78 ≤ d := by omega
      have hmul : 78 * 78 ≤ d * d := Nat.mul_le_mul hbound hbound
      omega
    have hi : d - 2 < 76 := by omega
    have hindex : d - 2 + 2 = d := by omega
    have htrial := trials (d - 2) hi
    rw [hindex] at htrial
    exact htrial.elim (fun h => (Nat.not_lt_of_ge hsq) h)
      (fun h => h (Nat.mod_eq_zero_of_dvd hdvd))
  · intro hp
    refine ⟨hp.two_le, ?_⟩
    intro i _
    by_cases hsq : q < (i + 2) * (i + 2)
    · exact Or.inl hsq
    · refine Or.inr ?_
      intro hmod
      rcases hp.eq_one_or_self_of_dvd (i + 2) (Nat.dvd_of_mod_eq_zero hmod) with h | h
      · omega
      · rw [h] at hsq
        have hmul : q * 2 ≤ q * q := Nat.mul_le_mul_left q hp.two_le
        have hq₂ := hp.two_le
        omega

private theorem mem_primesIn {P X q : Nat} (hX : X ≤ 6000) :
    q ∈ primesIn P X ↔ P ≤ q ∧ q ≤ X ∧ q.Prime := by
  simp only [primesIn, List.mem_filter, List.mem_map, List.mem_range]
  constructor
  · rintro ⟨⟨i, hi, rfl⟩, htrial⟩
    have hqX : P + i ≤ X := by omega
    exact ⟨by omega, hqX, (trialPrime_eq_true_iff (le_trans hqX hX)).1 htrial⟩
  · rintro ⟨hPq, hqX, hprime⟩
    exact ⟨⟨q - P, by omega, by omega⟩,
      (trialPrime_eq_true_iff (le_trans hqX hX)).2 hprime⟩

private theorem primesIn_pairwise_lt (P X : Nat) :
    (primesIn P X).Pairwise (· < ·) := by
  unfold primesIn
  apply List.Pairwise.filter
  rw [List.pairwise_map]
  exact ((List.pairwise_lt_range (n := X + 1 - P))).imp (fun h => Nat.add_lt_add_left h P)

private theorem entries_cover_prime_lt_64 {P : Nat} (hP : P.Prime) (h64 : P < 64) :
    ∃ X : Nat, (P, X) ∈ entries := by
  have hmem : P ∈ entries.map Prod.fst := by
    interval_cases P <;> first | (revert hP; decide)
  obtain ⟨⟨p, X⟩, hrow, heq⟩ := List.mem_map.mp hmem
  change p = P at heq
  subst p
  exact ⟨X, hrow⟩

private theorem exists_passing_entry_of_prime_lt_64 {P : Nat} (hP : P.Prime) (h64 : P < 64) :
    ∃ X : Nat, (P, X) ∈ entries ∧ check P X = true := by
  obtain ⟨X, hrow⟩ := entries_cover_prime_lt_64 hP h64
  exact ⟨X, hrow, List.all_eq_true.mp entriesPass (P, X) hrow⟩

set_option maxRecDepth 20000 in
private theorem entriesEndPrime :
    entries.all (fun row => trialPrime row.2) = true := by
  decide

private theorem check_bounds {P X : ℕ} (h : check P X = true) :
    P ≤ X ∧ X ≤ 6000 ∧
      upperProduct (primesIn P X) ≤ 2 * scale ∧
      2 * scale < lowerProduct (primesIn P X) := by
  simp only [check, Bool.and_eq_true, decide_eq_true_eq, and_assoc] at h
  obtain ⟨_, hPX, hX, hUpper, hLower⟩ := h
  refine ⟨hPX, hX, ?_, hLower⟩
  split at hUpper
  · have heq : upperProduct (primesIn P X) = 2 * scale := by
      simpa using hUpper
    exact heq.le
  · have hlt : upperProduct (primesIn P X) < 2 * scale := by
      simpa using hUpper
    exact hlt.le

private theorem cast_list_prod (ps : List ℕ) (f : ℕ → ℚ) :
    ((ps.map f).prod : ℝ) = (ps.map (fun q => (f q : ℝ))).prod := by
  induction ps with
  | nil => simp
  | cons p ps ih =>
      simp only [List.map_cons, List.prod_cons, Rat.cast_mul, ih]

private theorem cast_upperFactor (q : ℕ) :
    (upperFactor q : ℝ) = eulerFactor q := by
  simp [upperFactor, eulerFactor]

private theorem cast_lowerFactor (q : ℕ) (hq : 2 ≤ q) :
    (lowerFactor q : ℝ) = ksFactor q := by
  have hqR : (2 : ℝ) ≤ q := by exact_mod_cast hq
  have hq0 : (q : ℝ) ≠ 0 := by linarith
  have hq1 : (q : ℝ) - 1 ≠ 0 := by linarith
  unfold lowerFactor
  push_cast
  unfold ksFactor
  try unfold eulerFactor
  field_simp [hq0, hq1]; ring

/-- A passing table row supplies the two real product inequalities on its prime interval. -/
private theorem interval_bounds {P X : ℕ} (hX : X ≤ 6000)
    (hUpper : upperProduct (primesIn P X) ≤ 2 * scale)
    (hLower : 2 * scale < lowerProduct (primesIn P X)) :
    (∏ q ∈ (Icc P X).filter Nat.Prime, eulerFactor q) ≤ 2 ∧
      2 < ∏ q ∈ (Icc P X).filter Nat.Prime, ksFactor q := by
  let ps := primesIn P X
  have hmem (q : ℕ) : q ∈ ps ↔ P ≤ q ∧ q ≤ X ∧ q.Prime :=
    mem_primesIn hX
  have hset : ps.toFinset = (Icc P X).filter Nat.Prime := by
    ext q
    simp only [List.mem_toFinset, Finset.mem_filter, Finset.mem_Icc, hmem]; tauto
  have hn : ps.Nodup :=
    (primesIn_pairwise_lt P X).imp (fun h => ne_of_lt h)
  obtain ⟨hl, hu⟩ :=
    sourceFactorBounds ps (fun q hq => ((hmem q).1 hq).2.2.two_le)
  have hs : (0 : ℚ) < (scale : ℚ) := by
    exact_mod_cast (show 0 < scale by unfold scale; decide)
  have huQ : (ps.map upperFactor).prod ≤ (2 : ℚ) := hu.trans
    ((div_le_iff₀ hs).2 (by exact_mod_cast hUpper))
  have hlQ : (2 : ℚ) < (ps.map lowerFactor).prod :=
    lt_of_lt_of_le ((lt_div_iff₀ hs).2 (by exact_mod_cast hLower)) hl
  have huR : ((ps.map upperFactor).prod : ℝ) ≤ 2 := by exact_mod_cast huQ
  have hlR : (2 : ℝ) < ((ps.map lowerFactor).prod : ℝ) := by exact_mod_cast hlQ
  rw [cast_list_prod, ← List.prod_toFinset _ hn, hset] at huR hlR
  constructor
  · simpa only [cast_upperFactor] using huR
  · refine hlR.trans_le (le_of_eq ?_)
    apply Finset.prod_congr rfl
    intro q hq
    exact cast_lowerFactor q (Finset.mem_filter.mp hq).2.two_le

/-- The Norton and KS crossing lengths are strictly separated when the starting prime is below 64. -/
private theorem ks_lt_a_of_prime_lt_64 {n : ℕ}
    (h64 : prime (n - 1) < 64) : KS n < a n := by
  let P := prime (n - 1)
  have hP : P.Prime := Nat.prime_nth_prime _
  obtain ⟨X, hrow, hcheck⟩ := exists_passing_entry_of_prime_lt_64 hP h64
  obtain ⟨hPX, hX, hUpper, hLower⟩ := check_bounds hcheck
  have htrial : trialPrime X = true :=
    List.all_eq_true.mp entriesEndPrime (P, X) hrow
  have hXprime : X.Prime := (trialPrime_eq_true_iff hX).1 htrial
  let j := Nat.count Nat.Prime X
  have hj : prime j = X := Nat.nth_count hXprime
  have hstart : n - 1 ≤ j :=
    prime_strictMono.le_iff_le.mp (show prime (n - 1) ≤ prime j by rw [hj]; exact hPX)
  let k := j + 1 - (n - 1)
  have hk : 0 < k := by dsimp [k]; omega
  have hend : n - 1 + k - 1 = j := by dsimp [k]; omega
  obtain ⟨hN, hK⟩ := interval_bounds hX hUpper hLower
  have hstartPrime : P = prime (n - 1) := rfl
  have hendPrime : X = prime (n - 1 + k - 1) := by rw [hend, hj]
  rw [prod_primes_Icc_eq_block eulerFactor hk hstartPrime hendPrime] at hN
  rw [prod_primes_Icc_eq_block ksFactor hk hstartPrime hendPrime] at hK
  have hKS : KS n ≤ k := csInf_le'
    (show k ∈ {j : ℕ | 1 ≤ j ∧ 2 < ksProduct n j} from ⟨hk, hK⟩)
  exact hKS.trans_lt (lt_a_of_nortonProduct_le hN)

/-- The logarithmic perturbation retains more than `31/32` of `1/q²`. -/
private theorem perturbation_gt {q : ℕ} (hq : 64 ≤ q) :
    31 / (32 * (q : ℝ) ^ 2) < perturbation q := by
  let p := (q : ℝ)
  let u := (p - 1) / p ^ 3
  change 31 / (32 * p ^ 2) < Real.log (1 + u)
  have hp : 64 ≤ p := by
    change (64 : ℝ) ≤ (q : ℝ)
    exact_mod_cast hq
  have hp0 : 0 < p := by linarith
  have hu : 0 < u := by
    dsimp [u]
    exact div_pos (by linarith) (by positivity)
  have h1u : 0 < 1 + u := by linarith
  have hscale : p ^ 2 * u = (p - 1) / p := by
    dsimp [u]
    field_simp [hp0.ne']
  have hul : 63 / 64 ≤ p ^ 2 * u := by
    rw [hscale]
    exact (le_div_iff₀ hp0).2 (by linarith)
  have huu : u < 1 / p ^ 2 := by
    apply (lt_div_iff₀ (by positivity : 0 < p ^ 2)).2
    rw [mul_comm u, hscale]
    exact (div_lt_iff₀ hp0).2 (by linarith)
  have hus : u ≤ 1 / 4096 := by
    apply huu.le.trans
    apply one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 4096)
    nlinarith only [mul_nonneg (sub_nonneg.2 hp) (show 0 ≤ p + 64 by linarith)]
  have hlinear : u / (1 + u) ≤ Real.log (1 + u) := by
    have heq : 1 - (1 + u)⁻¹ = u / (1 + u) := by
      field_simp [h1u.ne']
      ring
    rw [← heq]
    exact Real.one_sub_inv_le_log_of_pos h1u
  apply lt_of_lt_of_le ?_ hlinear
  apply (div_lt_div_iff₀ (by positivity : 0 < 32 * p ^ 2) h1u).2
  calc
    31 * (1 + u) < 32 * (63 / 64 : ℝ) := by linarith
    _ ≤ u * (32 * p ^ 2) := by linarith only [hul]

/-- A perturbation larger than the last KS increment leaves the Norton product
below two at the first KS crossing. -/
private theorem ks_lt_a_of_last_increment_lt_perturbation (n : ℕ)
    (hpert : Real.log (ksFactor (prime (n - 1 + KS n - 1))) <
      ∑ i ∈ Ico (n - 1) (n - 1 + KS n), perturbation (prime i)) :
    KS n < a n := by
  have hlogs : Real.log (ksProduct n (KS n)) =
      Real.log (nortonProduct n (KS n)) +
        ∑ i ∈ Ico (n - 1) (n - 1 + KS n), perturbation (prime i) := by
    rw [log_ksProduct, Finset.sum_add_distrib, log_nortonProduct]
  have hexcess := (ks_crossing_excess n).2
  rw [← ksFactor_log (q := prime (n - 1 + KS n - 1)) (Nat.prime_nth_prime _)] at hexcess
  have hlog : Real.log (nortonProduct n (KS n)) < Real.log 2 := by
    linarith only [hlogs, hexcess, hpert]
  have hN : nortonProduct n (KS n) < 2 :=
    (Real.log_lt_log_iff (nortonProduct_pos n (KS n)) (by norm_num)).mp hlog
  exact lt_a_of_nortonProduct_le hN.le

/-- Counting primes from the first through the last prime in the block gives
an upper bound for its length using the two reduced residue classes modulo six. -/
private theorem three_mul_length_le_last_prime {s k : ℕ}
    (hk : 0 < k) (hP : 64 ≤ prime s) : 3 * k ≤ prime (s + k - 1) := by
  let P := prime s
  let B := prime (s + k - 1)
  change 64 ≤ P at hP
  change 3 * k ≤ B
  have hPB : P ≤ B := prime_strictMono.monotone (by omega)
  have hBprime : B.Prime := Nat.prime_nth_prime _
  have hcountP : Nat.primeCounting' P = s := Nat.primeCounting'_nth_eq s
  have hcountB : Nat.primeCounting' B = s + k - 1 := Nat.primeCounting'_nth_eq _
  have hcountEnd : Nat.primeCounting' (B + 1) = s + k := by
    change Nat.count Nat.Prime (B + 1) = _
    rw [Nat.count_succ, ite_eq_left hBprime]
    change Nat.primeCounting' B + 1 = _
    rw [hcountB]
    omega
  let span := B + 1 - P
  have hend : P + span = B + 1 := by dsimp [span]; omega
  have hcount := Nat.primeCounting'_add_le (a := 6) (k := P) (by decide) (by omega) span
  have hphi : Nat.totient 6 = 2 := by decide
  rw [hend, hcountEnd, hcountP, hphi] at hcount
  have hdiv : span / 6 * 6 ≤ span := Nat.div_mul_le_self _ _
  dsimp [span] at hcount hdiv
  omega

private theorem log_ksFactor_lt_mul_inv {q : ℕ} (hq : 64 ≤ q) :
    Real.log (ksFactor q) < (32 / 31 : ℝ) * (q : ℝ)⁻¹ := by
  let x := (q : ℝ)
  have hx : 64 ≤ x := by
    change (64 : ℝ) ≤ (q : ℝ)
    exact_mod_cast hq
  have hx0 : 0 < x := by linarith
  have hx1 : 0 < x - 1 := by linarith
  have hx2 : 0 < x - 2 := by linarith
  change Real.log (x / (x - 1) + 1 / x ^ 2) < _
  have hpos : 0 < x / (x - 1) + 1 / x ^ 2 :=
    add_pos (div_pos hx0 hx1) (by positivity)
  have hfactor : x / (x - 1) - 1 = 1 / (x - 1) := by
    field_simp [hx1.ne']
    ring
  have hdiff : 1 / ((x - 2) * (x - 1)) = 1 / (x - 2) - 1 / (x - 1) := by
    field_simp [hx1.ne', hx2.ne']
    ring
  have hsmall : 1 / x ^ 2 < 1 / ((x - 2) * (x - 1)) := by
    apply (div_lt_div_iff₀ (by positivity) (mul_pos hx2 hx1)).2
    nlinarith only [hx2]
  rw [hdiff] at hsmall
  calc
    Real.log (x / (x - 1) + 1 / x ^ 2) ≤ 1 / (x - 1) + 1 / x ^ 2 := by
      linarith only [Real.log_le_sub_one_of_pos hpos, hfactor]
    _ < 1 / (x - 2) := by linarith only [hsmall]
    _ ≤ (32 / 31 : ℝ) * (q : ℝ)⁻¹ := by
      change 1 / (x - 2) ≤ (32 / 31 : ℝ) * x⁻¹
      rw [← div_eq_mul_inv, div_div]
      apply (div_le_div_iff₀ hx2 (by positivity)).2
      linarith only [hx]

/-- The perturbations across the first KS crossing exceed its last increment
when the starting prime is at least 64. -/
private theorem ks_lt_a_of_prime_ge_64 {n : ℕ} (hP : 64 ≤ prime (n - 1)) :
    KS n < a n := by
  let s := n - 1
  let k := KS n
  let B := prime (s + k - 1)
  let block := Ico s (s + k)
  let reciprocal (i : ℕ) : ℝ := (prime i : ℝ)⁻¹
  let reciprocalSum := ∑ i ∈ block, reciprocal i
  let squareSum := ∑ i ∈ block, reciprocal i ^ 2
  let perturbationSum := ∑ i ∈ block, perturbation (prime i)
  have hk : 0 < k := (KS_spec n).1
  have hB : 64 ≤ B := hP.trans (prime_strictMono.monotone (by omega : s ≤ s + k - 1))
  have hB0 : (0 : ℝ) < B := by exact_mod_cast (show 0 < B by omega)
  have hprime : ∀ i ∈ block, 64 ≤ prime i :=
    fun i hi => hP.trans (prime_strictMono.monotone (mem_Ico.mp hi).1)
  have hcard : block.card = k := by simp [block]
  have hcount : (3 : ℝ) * (k : ℝ) ≤ B := by
    exact_mod_cast (three_mul_length_le_last_prime hk hP : 3 * k ≤ B)

  have hcross : Real.log 2 < ∑ i ∈ block, Real.log (ksFactor (prime i)) := by
    have hsum : Real.log (ksProduct n k) = ∑ i ∈ block, Real.log (ksFactor (prime i)) := by
      rw [log_ksProduct]
      exact sum_congr rfl (fun i _ => (ksFactor_log (q := prime i) (Nat.prime_nth_prime i)).symm)
    rw [← hsum]
    exact sub_pos.mp (ks_crossing_excess n).1
  have hlogBound :
      (∑ i ∈ block, Real.log (ksFactor (prime i))) ≤ (32 / 31 : ℝ) * reciprocalSum := by
    change _ ≤ (32 / 31 : ℝ) * ∑ i ∈ block, reciprocal i
    rw [Finset.mul_sum]
    exact sum_le_sum (fun i hi => (log_ksFactor_lt_mul_inv (hprime i hi)).le)
  have hlogTwo : (2 : ℝ) / 3 ≤ Real.log 2 := by
    have h := Real.le_log_one_add_of_nonneg (show (0 : ℝ) ≤ 1 by norm_num)
    norm_num at h
    exact h
  have hrecip : (31 / 48 : ℝ) < reciprocalSum := by
    linarith only [hlogTwo, hcross, hlogBound]
  have hsq : (31 / 48 : ℝ) ^ 2 < reciprocalSum ^ 2 :=
    (sq_lt_sq₀ (by norm_num) ((by norm_num : (0 : ℝ) ≤ 31 / 48).trans hrecip.le)).2 hrecip

  have hCS : reciprocalSum ^ 2 ≤ (k : ℝ) * squareSum := by
    simpa [reciprocalSum, squareSum, hcard] using
      Finset.sum_mul_sq_le_sq_mul_sq block (fun _ => (1 : ℝ)) reciprocal
  have hsquare0 : 0 ≤ squareSum := sum_nonneg (fun i _ => sq_nonneg (reciprocal i))
  have hweighted : (31 / 48 : ℝ) ^ 2 < ((B : ℝ) / 3) * squareSum :=
    hsq.trans_le (hCS.trans (mul_le_mul_of_nonneg_right (by linarith only [hcount]) hsquare0))
  have hpert : (31 / 32 : ℝ) * squareSum ≤ perturbationSum := by
    change (31 / 32 : ℝ) * (∑ i ∈ block, reciprocal i ^ 2) ≤ _
    rw [Finset.mul_sum]
    refine sum_le_sum (fun i hi => ?_)
    simpa only [reciprocal, inv_pow, div_eq_mul_inv, mul_inv_rev, mul_assoc,
      mul_left_comm, mul_comm] using (perturbation_gt (hprime i hi)).le
  have hscaled : (3 * (31 / 32) * (31 / 48) ^ 2 : ℝ) < (B : ℝ) * perturbationSum := by
    have h := mul_lt_mul_of_pos_left hweighted (by norm_num : (0 : ℝ) < 3 * (31 / 32))
    nlinarith only [h, mul_le_mul_of_nonneg_left hpert hB0.le]
  have hpertLower : (9 : ℝ) / (8 * B) < perturbationSum := by
    apply (div_lt_iff₀ (by positivity : 0 < 8 * (B : ℝ))).2
    nlinarith only [hscaled]

  apply ks_lt_a_of_last_increment_lt_perturbation
  change Real.log (ksFactor B) < perturbationSum
  calc
    Real.log (ksFactor B) < (32 / 31 : ℝ) * (B : ℝ)⁻¹ := log_ksFactor_lt_mul_inv hB
    _ = (32 : ℝ) / (31 * B) := by rw [← div_eq_mul_inv, div_div]
    _ < (9 : ℝ) / (8 * B) := by
      apply (div_lt_div_iff₀ (by positivity) (by positivity)).2
      nlinarith only [hB0]
    _ < perturbationSum := hpertLower

/-- The Kalita–Sakia product crosses two in fewer factors than the Norton product. -/
theorem ks_lt_a (n : ℕ) : KS n < a n := by
  by_cases h : 64 ≤ prime (n - 1)
  · exact ks_lt_a_of_prime_ge_64 h
  · exact ks_lt_a_of_prime_lt_64 (lt_of_not_ge h)

end D5.S3.Arith.Abundancy.BeriZelinskyQuestion5
