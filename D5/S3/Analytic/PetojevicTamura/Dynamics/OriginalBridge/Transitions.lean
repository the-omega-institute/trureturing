/- GID: D5/S3/Analytic/PetojevicTamura/Dynamics/OriginalBridge/Transitions
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Absorbing words and holding times for the signed relation chain. -/

module

public import D5.S3.Analytic.PetojevicTamura.Dynamics.UniformCoalescence
import Mathlib.Data.Int.ModEq
public import Mathlib.NumberTheory.Padics.PadicVal.Basic
import Mathlib.NumberTheory.Multiplicity

/-!
# Absorbing words and holding phases

The signed relation chain of Petojević–Tamura, arXiv:2611.39424v1, §11.3,
admits finite absorbing words. The holding phase at positive levels is controlled
by the 2-adic valuation of the additive correction.
-/

public section

namespace PetojevicTamura.OriginalBridge

open UniformCoalescence

/-- Execute the coins in chronological order. -/
private def run (s : PairState) (w : List Bool) : PairState :=
  w.foldl step s

private theorem run_append (s : PairState) (u v : List Bool) :
    run s (u ++ v) = run (run s u) v := List.foldl_append ..

private theorem odd_power (d : ℕ) : (3 : ℤ) ^ d % 2 = 1 := by
  induction d with
  | zero => decide
  | succ d ih => rw [pow_succ, Int.mul_emod, ih]; decide

private theorem split_odd (b : ℤ) (hb : b ≠ 0) :
    ∃ k : ℕ, ∃ u : ℤ, u % 2 = 1 ∧ b = 2 ^ k * u := by
  induction m : b.natAbs using Nat.strong_induction_on generalizing b with
  | h m ih =>
    by_cases he : b % 2 = 0
    · have hmul : 2 * (b / 2) = b := by omega
      have hn : b / 2 ≠ 0 := by omega
      have habs : 2 * (b / 2).natAbs = b.natAbs := by
        simpa [Int.natAbs_mul] using congrArg Int.natAbs hmul
      obtain ⟨k, u, hu, hku⟩ := ih (b / 2).natAbs (by omega) (b / 2) hn rfl
      refine ⟨k + 1, u, hu, ?_⟩
      rw [← hmul, hku, pow_succ]
      ring
    · exact ⟨0, b, by omega, by simp⟩

private theorem even_product (k : ℕ) (u : ℤ) : (2 ^ (k + 1) * u) % 2 = 0 := by
  rw [pow_succ, show 2 ^ k * 2 * u = 2 * (2 ^ k * u) by ring]
  omega

private theorem run_halves (d k : ℕ) (u : ℤ) :
    run ⟨d, 2 ^ k * u⟩ (List.replicate k false) = ⟨d, u⟩ := by
  induction k with
  | zero => simp [run]
  | succ k ih =>
    have h : (2 ^ (k + 1) * u) / 2 = 2 ^ k * u := by
      rw [pow_succ, show 2 ^ k * 2 * u = 2 * (2 ^ k * u) by ring]
      omega
    simpa [run, List.replicate_succ, step, even_product, h] using ih

private theorem zero_level_descends (b : ℤ) (hb : b ≠ 0) :
    ∃ w : List Bool, ∃ c : ℤ, run ⟨0, b⟩ w = ⟨0, c⟩ ∧ c.natAbs < b.natAbs := by
  by_cases he : b % 2 = 0
  · refine ⟨[false], b / 2, by simp [run, step, he], ?_⟩
    have hmul : 2 * (b / 2) = b := by omega
    have habs : 2 * (b / 2).natAbs = b.natAbs := by
      simpa [Int.natAbs_mul] using congrArg Int.natAbs hmul
    omega
  · by_cases hb' : b = -1
    · subst b
      exact ⟨[true, false, true], 0, by decide, by decide⟩
    · have hbodd : b % 2 = 1 := by omega
      let z := (3 * b + 1) / 2
      have hz : 2 * z = 3 * b + 1 := by dsimp [z]; omega
      have hz0 : z ≠ 0 := by omega
      obtain ⟨k, u, hu, hku⟩ := split_odd z hz0
      have hpow : 1 ≤ (2 : ℤ) ^ k := one_le_pow₀ (by decide)
      have habs : z.natAbs = (2 : ℤ).natAbs ^ k * u.natAbs := by
        rw [hku, Int.natAbs_mul, Int.natAbs_pow]
      have hpow' : 1 ≤ (2 : ℤ).natAbs ^ k := by norm_num; exact Nat.one_le_two_pow
      have hule : u.natAbs ≤ z.natAbs := by
        rw [habs]
        exact Nat.le_mul_of_pos_left _ hpow'
      have hsign : 0 ≤ z → 0 ≤ u := by
        rw [hku]
        exact (mul_nonneg_iff_of_pos_left (by omega : 0 < (2 : ℤ) ^ k)).1
      have hbound : ((u - 1) / 2).natAbs < b.natAbs := by
        by_cases hpos : 0 ≤ b
        · have hu0 := hsign (by omega)
          omega
        · omega
      refine ⟨[false] ++ List.replicate k false ++ [true], (u - 1) / 2, ?_, hbound⟩
      rw [run_append, run_append]
      have hfirst : run ⟨0, b⟩ [false] = ⟨1, z⟩ := by simp [run, step, he, z]
      rw [hfirst, hku, run_halves]
      simp [run, step, hu]

private theorem one_level_down (d : ℕ) (b : ℤ) :
    ∃ w : List Bool, ∃ c : ℤ, run ⟨d + 1, b⟩ w = ⟨d, c⟩ := by
  have down (a : ℤ) (ha : a ≠ 0) :
      ∃ w : List Bool, ∃ c : ℤ, run ⟨d + 1, a⟩ w = ⟨d, c⟩ := by
    obtain ⟨k, u, hu, rfl⟩ := split_odd a ha
    refine ⟨List.replicate k false ++ [true], (u - 3 ^ d) / 2, ?_⟩
    rw [run_append, run_halves]
    simp [run, step, hu]
  by_cases hb : b = 0
  · subst b
    let a : ℤ := (1 - 3 ^ (d + 1)) / 2
    have hp : (3 : ℤ) ^ (d + 1) % 2 = 1 := odd_power _
    have hl : (1 : ℤ) ≤ 3 ^ d := one_le_pow₀ (by decide)
    have hlt : (1 : ℤ) < 3 ^ (d + 1) := by rw [pow_succ]; linarith
    have ha : a ≠ 0 := by dsimp [a]; omega
    obtain ⟨w, c, hw⟩ := down a ha
    refine ⟨[true] ++ w, c, ?_⟩
    rwa [run_append, show run ⟨d + 1, 0⟩ [true] = ⟨d + 1, a⟩ by simp [run, step, a]]
  · exact down b hb

/-- Each signed oriented state admits a finite word leading to balanced coalescence. -/
private theorem exists_absorbing_word (s : PairState) : ∃ w : List Bool, run s w = absorbed := by
  obtain ⟨d, b⟩ := s
  induction d generalizing b with
  | zero =>
    induction m : b.natAbs using Nat.strong_induction_on generalizing b with
    | h m ih =>
      by_cases hb : b = 0
      · exact ⟨[], by simp [hb, run, absorbed]⟩
      · obtain ⟨u, c, hu, hc⟩ := zero_level_descends b hb
        obtain ⟨v, hv⟩ := ih c.natAbs (by omega) c rfl
        exact ⟨u ++ v, by rw [run_append, hu, hv]⟩
  | succ d ih =>
    obtain ⟨u, c, hu⟩ := one_level_down d b
    obtain ⟨v, hv⟩ := ih c
    exact ⟨u ++ v, by rw [run_append, hu, hv]⟩

private theorem even_children (d k : ℕ) (u q : ℤ)
    (hq : (3 : ℤ) ^ d - 1 = 2 ^ (k + 1) * q) :
    (2 ^ (k + 1) * u : ℤ) / 2 = 2 ^ k * u ∧
    (3 * (2 ^ (k + 1) * u) + 1 - 3 ^ d : ℤ) / 2 = 2 ^ k * (3 * u - q) := by
  constructor
  · rw [show (2 ^ (k + 1) * u : ℤ) = 2 * (2 ^ k * u) by rw [pow_succ]; ring]
    omega
  · have h : (3 * (2 ^ (k + 1) * u) + 1 - 3 ^ d : ℤ) =
        2 * (2 ^ k * (3 * u - q)) := by
      calc
        _ = 3 * (2 ^ (k + 1) * u) - (3 ^ d - 1) := by ring
        _ = _ := by rw [hq, pow_succ]; ring
    rw [h]
    omega

private instance : Fact (Nat.Prime 2) := ⟨Nat.prime_two⟩

private theorem three_pow_sub_ne_zero (d : ℕ) (hd : 0 < d) : (3 : ℤ) ^ d - 1 ≠ 0 := by
  have h : (1 : ℤ) < 3 ^ d := one_lt_pow₀ (by norm_num) (by omega)
  omega

/-- The holding threshold is the valuation of the fixed-level additive correction. -/
@[expose] def threshold (d : ℕ) : ℕ := padicValInt 2 ((3 : ℤ) ^ d - 1)

private theorem val_eq_of_odd_factor (a u : ℤ) (k : ℕ)
    (ha : a = 2 ^ k * u) (hu : u % 2 = 1) : padicValInt 2 a = k := by
  have hu0 : u ≠ 0 := by omega
  have hp0 : (2 : ℤ) ^ k ≠ 0 := pow_ne_zero _ (by decide)
  rw [ha, padicValInt.mul hp0 hu0]
  have hval : padicValInt 2 u = 0 := padicValInt.eq_zero_of_not_dvd (by omega)
  have hpow : padicValInt 2 ((2 : ℤ) ^ k) = k := by
    rw [padicValInt, Int.natAbs_pow]
    exact padicValNat.prime_pow _
  omega

private theorem odd_factor_at_val (a : ℤ) (ha : a ≠ 0) :
    ∃ u : ℤ, u % 2 = 1 ∧ a = 2 ^ padicValInt 2 a * u := by
  obtain ⟨k, u, hu, hk⟩ := split_odd a ha
  exact ⟨u, hu, by rw [val_eq_of_odd_factor a u k hk hu]; exact hk⟩

private theorem emult_eq_val (a : ℤ) (ha : a ≠ 0) :
    emultiplicity (2 : ℤ) a = (padicValInt 2 a : ℕ∞) := by
  rw [padicValInt.of_ne_one_ne_zero]
  exact (Int.finiteMultiplicity_iff.mpr ⟨by decide, ha⟩).emultiplicity_eq_multiplicity

/-- The valuation threshold at a positive level is given by the paper's LTE identity. -/
theorem threshold_eq (d : ℕ) (hd : 0 < d) :
    threshold d = if d % 2 = 0 then 2 + padicValNat 2 d else 1 := by
  have hpow := three_pow_sub_ne_zero d hd
  by_cases h : d % 2 = 0
  · have he : Even d := ⟨d / 2, by omega⟩
    have hn : (d : ℤ) ≠ 0 := by exact_mod_cast (by omega : d ≠ 0)
    have hLTE := Int.two_pow_sub_pow (x := 3) (y := 1) (by decide) (by decide) he
    simp only [one_pow] at hLTE
    rw [show (3 + 1 : ℤ) = 4 by decide, show (3 - 1 : ℤ) = 2 by decide,
      emult_eq_val _ hpow, emult_eq_val 4 (by decide),
      emult_eq_val 2 (by decide), emult_eq_val _ hn] at hLTE
    have h4 : padicValInt 2 (4 : ℤ) = 2 :=
      val_eq_of_odd_factor 4 1 2 (by decide) (by decide)
    have h2 : padicValInt 2 (2 : ℤ) = 1 := padicValInt_self
    rw [h4, h2, padicValInt.of_nat, ← ENat.natCast_one, ← ENat.natCast_add, ← ENat.natCast_add,
      ← ENat.natCast_add, ENat.natCast_inj] at hLTE
    simp only [threshold, h, ite_true]
    omega
  · have hc : (3 : ℤ) ^ d ≡ 3 [ZMOD 4] := by
      have hg : (9 : ℤ) ≡ 1 [ZMOD 4] := by decide
      have hd' : d = 2 * (d / 2) + 1 := by omega
      conv_lhs => rw [hd', pow_succ, pow_mul]
      simpa only [show (3 : ℤ) ^ 2 = 9 by decide, one_pow, one_mul] using
        (hg.pow (d / 2)).mul_right 3
    have hmod : (3 : ℤ) ^ d % 4 = 3 := hc
    have ho : ((3 ^ d - 1 : ℤ) / 2) % 2 = 1 := by omega
    have hf : (3 : ℤ) ^ d - 1 = 2 ^ 1 * ((3 ^ d - 1) / 2) := by
      rw [pow_one]
      omega
    simpa [threshold, h] using val_eq_of_odd_factor _ _ 1 hf ho

private theorem threshold_pos (d : ℕ) (hd : 0 < d) : 0 < threshold d := by
  rw [threshold_eq d hd]
  split <;> omega

private theorem two_pow_dvd_iff (n : ℕ) (a : ℤ) :
    (2 : ℤ) ^ n ∣ a ↔ a = 0 ∨ n ≤ padicValInt 2 a :=
  padicValInt_dvd_iff (p := 2) n a

/-- The expected number of holding steps before the level-changing step, at positive levels. -/
@[expose] def holdingPhase (s : PairState) : ℕ :=
  if s.level = 0 then 0
  else if (2 : ℤ) ^ threshold s.level ∣ s.offset then threshold s.level + 1
  else padicValInt 2 s.offset

theorem holdingPhase_le (s : PairState) : holdingPhase s ≤ threshold s.level + 1 := by
  unfold holdingPhase
  split
  · omega
  split
  · exact le_rfl
  · rename_i h
    rw [two_pow_dvd_iff] at h
    omega

private theorem phase_low (d k : ℕ) (u : ℤ) (hd : 0 < d)
    (hk : k < threshold d) (hu : u % 2 = 1) :
    holdingPhase ⟨d, 2 ^ k * u⟩ = k := by
  have hval := val_eq_of_odd_factor _ u k rfl hu
  have h0 : (2 : ℤ) ^ k * u ≠ 0 := mul_ne_zero (pow_ne_zero _ (by decide)) (by omega)
  have hnd : ¬ (2 : ℤ) ^ threshold d ∣ 2 ^ k * u := by
    rw [two_pow_dvd_iff, hval]
    omega
  simp [holdingPhase, Nat.ne_of_gt hd, hnd, hval]

private theorem phase_high (d : ℕ) (a : ℤ) (hd : 0 < d) :
    holdingPhase ⟨d, 2 ^ threshold d * a⟩ = threshold d + 1 := by
  simp [holdingPhase, Nat.ne_of_gt hd]

theorem holdingPhase_odd (d : ℕ) (b : ℤ) (hb : b % 2 = 1) :
    holdingPhase ⟨d, b⟩ = 0 := by
  cases d with
  | zero => simp [holdingPhase]
  | succ d =>
    simpa only [pow_zero, one_mul] using
      phase_low (d + 1) 0 b (Nat.succ_pos d) (threshold_pos _ (Nat.succ_pos d)) hb

/-- Exactly one unit of the expected holding time is used by an even step. -/
theorem holdingPhase_even (d : ℕ) (b : ℤ) (hd : 0 < d) (hb : b % 2 = 0) :
    holdingPhase (step ⟨d, b⟩ false) + holdingPhase (step ⟨d, b⟩ true) + 2 =
      2 * holdingPhase ⟨d, b⟩ := by
  obtain ⟨q, hqodd, hfact⟩ := odd_factor_at_val _ (three_pow_sub_ne_zero d hd)
  change (3 : ℤ) ^ d - 1 = 2 ^ threshold d * q at hfact
  have ht := threshold_pos d hd
  by_cases hh : (2 : ℤ) ^ threshold d ∣ b
  · obtain ⟨u, hu⟩ := hh
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : threshold d ≠ 0)
    have hfact' : (3 : ℤ) ^ d - 1 = 2 ^ (k + 1) * q := by simpa [hk] using hfact
    obtain ⟨h₀, h₁⟩ := even_children d k u q hfact'
    simp only [step, hb, ite_true, Bool.false_eq_true, ite_false]
    rw [hu, phase_high d _ hd, hk, h₀, h₁]
    have hk' : k < threshold d := by omega
    have halve (v : ℤ) (he : v % 2 = 0) :
        (2 ^ k * v : ℤ) = 2 ^ threshold d * (v / 2) := by
      have hv : v = 2 * (v / 2) := by omega
      conv_lhs => rw [hv]
      rw [hk, pow_succ]
      ring
    by_cases he : u % 2 = 0
    · rw [halve u he, phase_high d _ hd, phase_low d k _ hd hk' (by omega), hk]
      omega
    · rw [phase_low d k u hd hk' (by omega), halve _ (by omega), phase_high d _ hd, hk]
      omega
  · have hb0 : b ≠ 0 := by
      intro h
      exact hh (h ▸ dvd_zero _)
    obtain ⟨j, u, hu, hbu⟩ := split_odd b hb0
    have hj : j < threshold d := by
      rw [two_pow_dvd_iff, val_eq_of_odd_factor _ u j hbu hu] at hh
      omega
    have hj0 : j ≠ 0 := by
      intro hj0
      simp [hj0] at hbu
      omega
    obtain ⟨k, hk⟩ := Nat.exists_eq_succ_of_ne_zero hj0
    have hq (m : ℕ) (hm : m ≤ threshold d) :
        (3 : ℤ) ^ d - 1 = 2 ^ m * (2 ^ (threshold d - m) * q) := by
      rw [← mul_assoc, ← pow_add, Nat.add_sub_of_le hm, hfact]
    have hf : (3 : ℤ) ^ d - 1 = 2 ^ (k + 1) * (2 * (2 ^ (threshold d - (k + 2)) * q)) := by
      calc
        _ = 2 ^ (k + 2) * (2 ^ (threshold d - (k + 2)) * q) := hq _ (by omega)
        _ = _ := by rw [show k + 2 = (k + 1) + 1 by omega, pow_succ]; ring
    obtain ⟨h₀, h₁⟩ := even_children d k u _ hf
    simp only [step, hb, ite_true, Bool.false_eq_true, ite_false]
    rw [hbu, hk, h₀, h₁, phase_low d k u hd (by omega) hu,
      phase_low d k _ hd (by omega) (by omega), phase_low d (k + 1) _ hd (by omega) hu]
    omega

theorem survival_step (n : ℕ) (s : PairState) :
    survival (n + 1) s = (survival n (step s false) + survival n (step s true)) / 2 := rfl

theorem survival_at_absorbed (n : ℕ) : survival n absorbed = 0 := by
  induction n with
  | zero => simp [survival, mean]
  | succ n ih =>
    rw [survival_step]
    have h₀ : step absorbed false = absorbed := by decide
    have h₁ : step absorbed true = absorbed := by decide
    rw [h₀, h₁, ih]
    norm_num

theorem survival_bounded (n : ℕ) (s : PairState) : survival n s ≤ 1 := by
  induction n generalizing s with
  | zero => simp only [survival, mean]; split <;> norm_num
  | succ n ih =>
    rw [survival_step]
    linarith [ih (step s false), ih (step s true)]

private theorem survival_decreases (n : ℕ) (s : PairState) : survival (n + 1) s ≤ survival n s := by
  induction n generalizing s with
  | zero =>
    by_cases h : s = absorbed
    · simp [h, survival_at_absorbed]
    · simpa only [survival, mean, h, ite_false] using survival_bounded 1 s
  | succ n ih =>
    change (survival (n + 1) (step s false) + survival (n + 1) (step s true)) / 2 ≤
      (survival n (step s false) + survival n (step s true)) / 2
    linarith [ih (step s false), ih (step s true)]

private theorem survival_le_of_le {m n : ℕ} (hmn : m ≤ n) (s : PairState) :
    survival n s ≤ survival m s := by
  induction n, hmn using Nat.le_induction with
  | base => exact le_rfl
  | succ j _ ih => exact (survival_decreases j s).trans ih

/-- One absorbing word removes its full fair-coin mass from the finite tree. -/
private theorem survival_le_of_word (s : PairState) (w : List Bool) (hw : run s w = absorbed) :
    survival w.length s ≤ 1 - (1 / 2 : ℝ) ^ w.length := by
  induction w generalizing s with
  | nil =>
    have h : s = absorbed := hw
    simp [h, survival_at_absorbed]
  | cons coin w ih =>
    have h := ih (step s coin) hw
    simp only [List.length_cons, survival_step, pow_succ]
    cases coin
    · linarith [survival_bounded w.length (step s true)]
    · linarith [survival_bounded w.length (step s false)]

/-- A common number of steps and the same positive absorption mass work on a finite set. -/
theorem finite_set_absorption (F : Finset PairState) :
    ∃ K : ℕ, 1 ≤ K ∧ ∀ s ∈ F, survival K s ≤ 1 - (1 / 2 : ℝ) ^ K := by
  classical
  choose word hword using exists_absorbing_word
  let K := F.sup (fun s => (word s).length) + 1
  refine ⟨K, Nat.succ_pos _, fun s hs => ?_⟩
  have hwK : (word s).length ≤ K :=
    (Finset.le_sup (f := fun s => (word s).length) hs).trans (Nat.le_succ _)
  have hpow : (1 / 2 : ℝ) ^ K ≤ (1 / 2 : ℝ) ^ (word s).length :=
    pow_le_pow_of_le_one (by norm_num) (by norm_num) hwK
  exact (survival_le_of_le hwK s).trans
    ((survival_le_of_word s (word s) (hword s)).trans (sub_le_sub_left hpow _))

private theorem threshold_le (d : ℕ) : threshold d ≤ 2 + padicValNat 2 d := by
  cases d with
  | zero => simp [threshold]
  | succ d =>
    rw [threshold_eq d.succ (Nat.succ_pos d)]
    simp only [Nat.succ_eq_add_one]
    split <;> omega

theorem threshold_le_level (d : ℕ) : threshold d + 1 ≤ d + 3 := by
  have hv := (padicValNat_le_nat_log (p := 2) d).trans (Nat.log_le_self 2 d)
  have ht := threshold_le d
  omega

open scoped BigOperators

private theorem sum_valuation (n : ℕ) :
    (∑ i ∈ Finset.range n, padicValNat 2 (i + 1)) = padicValNat 2 n.factorial := by
  induction n with
  | zero => simp
  | succ n ih =>
    rw [Finset.sum_range_succ, ih, Nat.factorial_succ,
      padicValNat.mul (Nat.succ_ne_zero _) (Nat.factorial_ne_zero _), add_comm]

theorem sum_threshold (n : ℕ) :
    (∑ i ∈ Finset.range n, (threshold i + 1)) ≤ 4 * n := by
  cases n with
  | zero => simp
  | succ n =>
    rw [Finset.sum_range_succ']
    have h₀ : threshold 0 = 0 := by simp [threshold]
    rw [h₀, zero_add]
    have hsum := Finset.sum_le_sum (s := Finset.range n) (fun i _ =>
      Nat.add_le_add_right (threshold_le (i + 1)) 1)
    simp only [Finset.sum_add_distrib, Finset.sum_const, Finset.card_range, smul_eq_mul,
      sum_valuation] at hsum ⊢
    have hf := padicValNat_factorial_le (p := 2) n
    omega

end PetojevicTamura.OriginalBridge
