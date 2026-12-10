/- GID: D5/S1/Dynamics/Recurrence/VasilyevCyclesAndDivergence/Arithmetic
   generality: I
   mirror-B: D5/B/S1/Dynamics/Recurrence/VasilyevCyclesAndDivergence/Arithmetic
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Ceiling-step bounds and an upper convergent give return intervals and finite rotation counts. -/

import D5.S1.Dynamics.Recurrence.VasilyevForceDivergenceRefutation
import D5.S1.Phase.CharacteristicPalindromeContinuants
import Mathlib.Analysis.SpecialFunctions.Log.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Data.Int.Interval
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring
import Mathlib.Tactic.Tauto

/-! The ceiling-step return bounds, signed convergent estimates and finite window counts
used to choose the starting vertices. -/

set_option autoImplicit false

namespace D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence

noncomputable section

/-- Integer points in a closed real interval, including both endpoints. -/
def integerWindow (l h : ℝ) : Finset ℤ := Finset.Icc ⌈l⌉ ⌊h⌋

private theorem mem_integerWindow {l h : ℝ} {z : ℤ} :
    z ∈ integerWindow l h ↔ l ≤ (z : ℝ) ∧ (z : ℝ) ≤ h := by
  rw [integerWindow, Finset.mem_Icc, Int.ceil_le, Int.le_floor]

private theorem integerWindow_card_lower (l h : ℝ) :
    h - l - 1 ≤ ((integerWindow l h).card : ℝ) := by
  let d : ℤ := ⌊h⌋ + 1 - ⌈l⌉
  have hd : d ≤ (d.toNat : ℤ) := by omega
  have hdR : (d : ℝ) ≤ (d.toNat : ℝ) := by exact_mod_cast hd
  rw [integerWindow, Int.card_Icc]
  change h - l - 1 ≤ (d.toNat : ℝ)
  apply le_trans _ hdR
  dsimp [d]
  push_cast
  linarith only [Int.sub_one_lt_floor h, Int.ceil_lt_add_one l]

private theorem integerWindow_card_upper {l h : ℝ} (hlh : l ≤ h) :
    ((integerWindow l h).card : ℝ) ≤ h - l + 1 := by
  rw [integerWindow, Int.card_Icc]
  let d : ℤ := ⌊h⌋ + 1 - ⌈l⌉
  change (d.toNat : ℝ) ≤ h - l + 1
  by_cases hd : 0 ≤ d
  · have hc : (d.toNat : ℝ) = (d : ℝ) := by
      exact_mod_cast Int.toNat_of_nonneg hd
    rw [hc]
    dsimp [d]
    push_cast
    linarith only [Int.floor_le h, Int.le_ceil l]
  · have hz : d.toNat = 0 := by omega
    rw [hz, Nat.cast_zero]
    linarith only [hlh]

/-- A collision of two integer codes modulo a Bézout denominator identifies their
indices as long as both indices are in one half-open fundamental interval. -/
private theorem index_eq_of_code_eq {r s u v i j a b : ℤ}
    (hbez : u * r + v * s = 1)
    (hi : 0 ≤ i ∧ i < s) (hj : 0 ≤ j ∧ j < s)
    (hcode : s * a - r * i = s * b - r * j) : i = j := by
  have hmul : r * (i - j) = s * (a - b) := by linarith only [hcode]
  have hdiv : s ∣ i - j := by
    refine ⟨u * (a - b) + v * (i - j), ?_⟩
    calc
      i - j = (u * r + v * s) * (i - j) := by rw [hbez, one_mul]
      _ = u * (r * (i - j)) + v * (s * (i - j)) := by ring
      _ = _ := by rw [hmul]; ring
  rcases lt_trichotomy i j with hij | hij | hji
  · have hneg : s ∣ j - i := by
      simpa only [neg_sub] using (dvd_neg.mpr hdiv : s ∣ -(i - j))
    have hbound := Int.le_of_dvd (show 0 < j - i by omega) hneg
    omega
  · exact hij
  · have hbound := Int.le_of_dvd (show 0 < i - j by omega) hdiv
    omega

def multipleWindow (l h : ℝ) : Finset ℤ :=
  (integerWindow (l / 16) (h / 16)).image (fun z => 16 * z)

private theorem mem_multipleWindow {l h : ℝ} {z : ℤ} :
    z ∈ multipleWindow l h ↔ z ∈ integerWindow l h ∧ (16 : ℤ) ∣ z := by
  simp only [multipleWindow, Finset.mem_image]
  rw [mem_integerWindow]
  constructor
  · rintro ⟨q, hq, rfl⟩
    obtain ⟨hqlo, hqhi⟩ := mem_integerWindow.mp hq
    constructor
    · push_cast
      constructor <;> linarith only [hqlo, hqhi]
    · exact ⟨q, rfl⟩
  · rintro ⟨⟨hlo, hhi⟩, q, rfl⟩
    push_cast at hlo hhi
    refine ⟨q, mem_integerWindow.mpr ⟨?_, ?_⟩, rfl⟩
    · linarith only [hlo]
    · linarith only [hhi]

def eligibleStarts (l h : ℝ) : Finset ℤ := integerWindow l h \ multipleWindow l h

theorem mem_eligibleStarts {l h : ℝ} {z : ℤ} :
    z ∈ eligibleStarts l h ↔ l ≤ (z : ℝ) ∧ (z : ℝ) ≤ h ∧ ¬ (16 : ℤ) ∣ z := by
  simp only [eligibleStarts, Finset.mem_sdiff, mem_multipleWindow, mem_integerWindow]
  tauto

theorem card_eligible_starts_lower {l h : ℝ} (hlh : l ≤ h) :
    (15 / 16 : ℝ) * (h - l) - 2 ≤ (eligibleStarts l h).card := by
  have hsub : multipleWindow l h ⊆ integerWindow l h :=
    fun _ hz => (mem_multipleWindow.mp hz).1
  have hcard : (eligibleStarts l h).card + (multipleWindow l h).card =
      (integerWindow l h).card :=
    Finset.card_sdiff_add_card_eq_card hsub
  have hcardR : ((eligibleStarts l h).card : ℝ) + (multipleWindow l h).card =
      (integerWindow l h).card := by exact_mod_cast hcard
  have hmul : Function.Injective (fun z : ℤ => 16 * z) := by
    intro a b hab
    change 16 * a = 16 * b at hab
    omega
  have hbad : ((multipleWindow l h).card : ℝ) ≤ h / 16 - l / 16 + 1 := by
    rw [multipleWindow, Finset.card_image_of_injective _ hmul]
    apply integerWindow_card_upper
    linarith only [hlh]
  linarith only [hcardR, hbad, integerWindow_card_lower l h]

def rotationHits (s : ℤ) (θ l h : ℝ) : Finset ℤ := by
  classical
  exact (Finset.Ico 0 s).filter fun k =>
    ∃ m : ℤ, l ≤ (m : ℝ) - (k : ℝ) * θ ∧ (m : ℝ) - (k : ℝ) * θ ≤ h

theorem card_translated_rotation_window {r s u v : ℤ} {θ l h : ℝ}
    (hs : 0 < s) (hbez : u * r + v * s = 1) (hlh : l ≤ h)
    (hE : 0 ≤ (s : ℝ) * θ - r) :
    ((rotationHits s θ l h).card : ℝ) ≤
      (s : ℝ) * (h - l) + (s : ℝ) * ((s : ℝ) * θ - r) + 1 := by
  classical
  let E : ℝ := (s : ℝ) * θ - r
  let hits := rotationHits s θ l h
  have hit (k : ℤ) (hk : k ∈ hits) :
      ∃ m : ℤ, l ≤ (m : ℝ) - (k : ℝ) * θ ∧ (m : ℝ) - (k : ℝ) * θ ≤ h :=
    (Finset.mem_filter.mp hk).2
  have idx (k : ℤ) (hk : k ∈ hits) : 0 ≤ k ∧ k < s :=
    Finset.mem_Ico.mp (Finset.mem_filter.mp hk).1
  let m (k : ℤ) : ℤ := if hk : k ∈ hits then Classical.choose (hit k hk) else 0
  have m_spec (k : ℤ) (hk : k ∈ hits) :
      l ≤ (m k : ℝ) - (k : ℝ) * θ ∧ (m k : ℝ) - (k : ℝ) * θ ≤ h := by
    simpa [m, hk] using Classical.choose_spec (hit k hk)
  let code (k : ℤ) := s * m k - r * k
  let target := integerWindow ((s : ℝ) * l) ((s : ℝ) * h + (s : ℝ) * E)
  have hsR : 0 < (s : ℝ) := by exact_mod_cast hs
  have hmaps : Set.MapsTo code (↑hits : Set ℤ) (↑target : Set ℤ) := by
    intro k hk
    change k ∈ hits at hk
    change code k ∈ target
    obtain ⟨hk0, hks⟩ := idx k hk
    have hk0R : 0 ≤ (k : ℝ) := by exact_mod_cast hk0
    have hksR : (k : ℝ) ≤ (s : ℝ) := by exact_mod_cast hks.le
    obtain ⟨hmlo, hmhi⟩ := m_spec k hk
    have hcode : (code k : ℝ) =
        (s : ℝ) * ((m k : ℝ) - (k : ℝ) * θ) + (k : ℝ) * E := by
      dsimp [code, E]
      push_cast
      ring
    dsimp only [target]
    rw [mem_integerWindow, hcode]
    constructor
    · linarith only [mul_le_mul_of_nonneg_left hmlo hsR.le, mul_nonneg hk0R hE]
    · linarith only [mul_le_mul_of_nonneg_left hmhi hsR.le,
        mul_le_mul_of_nonneg_right hksR hE]
  have hinj : (↑hits : Set ℤ).InjOn code := by
    intro i hi j hj hij
    exact index_eq_of_code_eq hbez (idx i hi) (idx j hj) hij
  have hc := Finset.card_le_card_of_injOn code hmaps hinj
  have hcR : (hits.card : ℝ) ≤ (target.card : ℝ) := by exact_mod_cast hc
  have htarget : (s : ℝ) * l ≤ (s : ℝ) * h + (s : ℝ) * E := by
    linarith only [mul_le_mul_of_nonneg_left hlh hsR.le, mul_nonneg hsR.le hE]
  have hupper := integerWindow_card_upper htarget
  change (hits.card : ℝ) ≤ (s : ℝ) * (h - l) + (s : ℝ) * E + 1
  change (target.card : ℝ) ≤ (s : ℝ) * h + (s : ℝ) * E - (s : ℝ) * l + 1 at hupper
  linarith only [hcR, hupper]

end

open D5.S1.Dynamics.Recurrence.VasilyevForceDivergenceRefutation
open Function
open scoped Function

noncomputable abbrev upFactor : ℝ := 3 / 2
noncomputable abbrev startLower : ℝ := 27 / 25
noncomputable abbrev startUpper : ℝ := 109 / 100

def allUp : Set ℕ := Set.range (fun i : ℕ => U^[i] 1)

private theorem up_round (x : ℕ) : 2 * U x = 3 * x + x % 2 := by
  unfold U
  omega

theorem up_strictMono : StrictMono U := by
  intro a b hab
  unfold U
  omega

theorem up_iterate_bounds (x k : ℕ) :
    upFactor ^ k * (x : ℝ) ≤ (U^[k] x : ℝ) ∧
      (U^[k] x : ℝ) + 1 ≤ upFactor ^ k * ((x : ℝ) + 1) := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', pow_succ']
    have hround := up_round (U^[k] x)
    have hroundR : (2 : ℝ) * (U (U^[k] x) : ℝ) =
        3 * (U^[k] x : ℝ) + ((U^[k] x % 2 : ℕ) : ℝ) := by exact_mod_cast hround
    have hres : ((U^[k] x % 2 : ℕ) : ℝ) ≤ 1 := by
      exact_mod_cast (show U^[k] x % 2 ≤ 1 by omega)
    have hnonneg : 0 ≤ ((U^[k] x % 2 : ℕ) : ℝ) := Nat.cast_nonneg _
    have hscale := mul_le_mul_of_nonneg_left ih.1 (show 0 ≤ upFactor by norm_num)
    have hscale' := mul_le_mul_of_nonneg_left ih.2 (show 0 ≤ upFactor by norm_num)
    have hstepLower : upFactor * (U^[k] x : ℝ) ≤ (U (U^[k] x) : ℝ) := by
      unfold upFactor
      linarith only [hroundR, hnonneg]
    have hstepUpper : (U (U^[k] x) : ℝ) + 1 ≤ upFactor * ((U^[k] x : ℝ) + 1) := by
      unfold upFactor
      linarith only [hroundR, hres]
    exact ⟨by simpa only [mul_assoc] using hscale.trans hstepLower,
      by simpa only [mul_assoc] using hstepUpper.trans hscale'⟩

private theorem odd_input_before_four {x : ℕ} (hx : ¬ 16 ∣ x) :
    ∃ j < 4, U^[j] x % 2 = 1 := by
  by_contra h
  have evenAt (j : ℕ) (hj : j < 4) : U^[j] x % 2 = 0 := by
    have hn : U^[j] x % 2 ≠ 1 := fun he => h ⟨j, hj, he⟩
    omega
  have step (j : ℕ) (hj : j < 4) : 2 * U^[j + 1] x = 3 * U^[j] x := by
    rw [iterate_succ_apply', up_round, evenAt j hj, Nat.add_zero]
  have h0 := step 0 (by decide)
  have h1 := step 1 (by decide)
  have h2 := step 2 (by decide)
  have h3 := step 3 (by decide)
  change 2 * U^[1] x = 3 * x at h0
  change 2 * U^[2] x = 3 * U^[1] x at h1
  change 2 * U^[3] x = 3 * U^[2] x at h2
  change 2 * U^[4] x = 3 * U^[3] x at h3
  have hmul : 81 * x = 16 * U^[4] x := by omega
  apply hx
  exact (show Nat.Coprime 16 81 by decide).dvd_of_dvd_mul_left ⟨U^[4] x, hmul⟩

private theorem up_four_rounding_lower {x r : ℕ} (hr : 4 ≤ r) (hx : ¬ 16 ∣ x) :
    upFactor ^ r * ((x : ℝ) + 8 / 81) ≤ (U^[r] x : ℝ) := by
  obtain ⟨j, hj, hjodd⟩ := odd_input_before_four hx
  have hp : upFactor ^ (j + 1) * (8 / 81 : ℝ) ≤ 1 / 2 := by
    have hpow : upFactor ^ (j + 1) ≤ upFactor ^ (4 : ℕ) :=
      pow_le_pow_right₀ (by norm_num : 1 ≤ upFactor) (by omega)
    calc
      _ ≤ upFactor ^ (4 : ℕ) * (8 / 81 : ℝ) :=
        mul_le_mul_of_nonneg_right hpow (by norm_num)
      _ = 1 / 2 := by norm_num
  have hstep : (U^[j + 1] x : ℝ) = upFactor * (U^[j] x : ℝ) + 1 / 2 := by
    have he := up_round (U^[j] x)
    rw [hjodd] at he
    have heR : (2 : ℝ) * (U (U^[j] x) : ℝ) = 3 * (U^[j] x : ℝ) + 1 := by
      exact_mod_cast he
    rw [iterate_succ_apply']
    linarith only [heR]
  have hfirst : upFactor ^ (j + 1) * ((x : ℝ) + 8 / 81) ≤ (U^[j + 1] x : ℝ) := by
    rw [mul_add, hstep]
    have hb := mul_le_mul_of_nonneg_left (up_iterate_bounds x j).1
      (show 0 ≤ upFactor by norm_num)
    have hscaled : upFactor ^ (j + 1) * (x : ℝ) ≤ upFactor * (U^[j] x : ℝ) := by
      rw [pow_succ', mul_assoc]
      exact hb
    exact add_le_add hscaled hp
  let t := r - (j + 1)
  have ht : r = t + (j + 1) := by dsimp [t]; omega
  rw [ht, pow_add, mul_assoc, iterate_add_apply]
  exact (mul_le_mul_of_nonneg_left hfirst (by positivity)).trans
    (up_iterate_bounds (U^[j + 1] x) t).1

private theorem down_pos {y : ℕ} (hy : 0 < y) : 0 < D y := by
  unfold D
  omega

theorem down_lt_self {y : ℕ} (hy : 1 < y) : D y < y := by
  unfold D
  omega

theorem down_le_self (y : ℕ) : D y ≤ y := by
  unfold D
  omega

private theorem down_iterate_pos {y : ℕ} (hy : 0 < y) (k : ℕ) : 0 < D^[k] y := by
  induction k with
  | zero => simpa using hy
  | succ k ih => rw [iterate_succ_apply']; exact down_pos ih

private theorem down_iterate_sub_one {y : ℕ} (hy : 0 < y) (k : ℕ) :
    D^[k] y - 1 = (y - 1) / 2 ^ k := by
  have step (z : ℕ) (hz : 0 < z) : D z - 1 = (z - 1) / 2 := by
    unfold D
    omega
  induction k with
  | zero => simp
  | succ k ih =>
    rw [iterate_succ_apply', step _ (down_iterate_pos hy k), ih, Nat.div_div_eq_div_mul,
      pow_succ]

theorem down_iterate_window {y n : ℕ} (hy : 0 < y) (hn : 0 < n) (k : ℕ) :
    D^[k] y = n ↔ 2 ^ k * (n - 1) < y ∧ y ≤ 2 ^ k * n := by
  have hp : 0 < (2 : ℕ) ^ k := by positivity
  have hd := down_iterate_sub_one hy k
  have hpos := down_iterate_pos hy k
  constructor
  · intro h
    rw [h] at hd
    have hlo : (n - 1) * 2 ^ k ≤ y - 1 :=
      (Nat.le_div_iff_mul_le hp).mp (by omega)
    have hhi : y - 1 < n * 2 ^ k :=
      (Nat.div_lt_iff_lt_mul hp).mp (by omega)
    rw [Nat.mul_comm (n - 1)] at hlo
    rw [Nat.mul_comm n] at hhi
    exact ⟨by omega, by omega⟩
  · rintro ⟨hlo, hhi⟩
    have hlo' : (n - 1) * 2 ^ k ≤ y - 1 := by
      rw [Nat.mul_comm]; omega
    have hhi' : y - 1 < ((n - 1) + 1) * 2 ^ k := by
      rw [show n - 1 + 1 = n by omega, Nat.mul_comm]
      omega
    have he := Nat.div_eq_of_lt_le hlo' hhi'
    omega

/-- Return criterion for the two runs in the preregistered start interval. -/
theorem candidate_returns {r s n : ℕ} {δ : ℝ} (hr : 4 ≤ r) (hn : 0 < n)
    (hnd : ¬ 16 ∣ n) (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 1000000)
    (hdef : δ = 1 - upFactor ^ r / (2 : ℝ) ^ s)
    (hlo : startLower / δ ≤ (n : ℝ)) (hhi : (n : ℝ) ≤ startUpper / δ) :
    D^[s] (U^[r] n) = n := by
  have hp : 0 < (2 : ℝ) ^ s := by positivity
  have hq : upFactor ^ r / (2 : ℝ) ^ s = 1 - δ := by linarith only [hdef]
  have ha := (div_le_iff₀ hδ).mp hlo
  have hb := (le_div_iff₀ hδ).mp hhi
  have hlow := div_le_div_of_nonneg_right (up_four_rounding_lower hr hnd) hp.le
  have hu := (up_iterate_bounds n r).2
  have hu' : (U^[r] n : ℝ) ≤ upFactor ^ r * ((n : ℝ) + 1) := by linarith only [hu]
  have hhi' := div_le_div_of_nonneg_right hu' hp.le
  have scale (x : ℝ) : upFactor ^ r * x / (2 : ℝ) ^ s = (1 - δ) * x := by
    rw [mul_comm (upFactor ^ r) x, mul_div_assoc, hq, mul_comm]
  rw [scale] at hlow hhi'
  have hlt : (n : ℝ) - 1 < (U^[r] n : ℝ) / (2 : ℝ) ^ s := by
    unfold startUpper at hb
    nlinarith only [hlow, hb, hδsmall]
  have hle : (U^[r] n : ℝ) / (2 : ℝ) ^ s ≤ (n : ℝ) := by
    unfold startLower at ha
    nlinarith only [hhi', ha, hδ]
  have hc : ((n - 1 : ℕ) : ℝ) = (n : ℝ) - 1 := by
    rw [Nat.cast_sub (by omega : 1 ≤ n), Nat.cast_one]
  apply (down_iterate_window (by have := up_iterate_ge hn r; omega) hn s).mpr
  constructor
  · have hm := (lt_div_iff₀ hp).mp hlt
    rw [← hc, mul_comm] at hm
    exact_mod_cast hm
  · have hm := (div_le_iff₀ hp).mp hle
    rw [mul_comm] at hm
    exact_mod_cast hm

open GenContFract
open D5.S1.Phase.CharacteristicPalindromeScore
open D5.S1.Phase.CharacteristicPalindromeScoreCore

noncomputable section

def rotationAlpha : ℝ := Real.log upFactor / Real.log 2
def rotationTheta : ℝ := Real.log 2 / Real.log upFactor

theorem log_two_pos : 0 < Real.log (2 : ℝ) := Real.log_pos (by norm_num)
theorem log_up_pos : 0 < Real.log upFactor := Real.log_pos (by norm_num)

theorem half_lt_rotationAlpha : (1 / 2 : ℝ) < rotationAlpha := by
  have hlog : Real.log (2 : ℝ) < Real.log (upFactor ^ (2 : ℕ)) :=
    Real.strictMonoOn_log (by norm_num : (2 : ℝ) ∈ Set.Ioi 0)
      (by norm_num : upFactor ^ (2 : ℕ) ∈ Set.Ioi 0) (by norm_num)
  rw [Real.log_pow] at hlog
  norm_num only [Nat.cast_ofNat] at hlog
  unfold rotationAlpha
  apply (lt_div_iff₀ log_two_pos).mpr
  linarith only [hlog]

private theorem irrational_rotationAlpha : Irrational rotationAlpha := by
  rintro ⟨q, hq⟩
  have hqR : (0 : ℝ) < (q : ℝ) := by
    rw [hq]
    exact div_pos log_up_pos log_two_pos
  have hqpos : (0 : ℚ) < q := by exact_mod_cast hqR
  have hn : 0 < q.num := Rat.num_pos.mpr hqpos
  have hd : 0 < q.den := q.pos
  have hcast : (q.num.toNat : ℝ) = (q.num : ℝ) := by
    exact_mod_cast Int.toNat_of_nonneg hn.le
  have hlin : (q.den : ℝ) * Real.log (3 : ℝ) =
      ((q.num.toNat + q.den : ℕ) : ℝ) * Real.log (2 : ℝ) := by
    unfold rotationAlpha at hq
    change (q : ℝ) = Real.log ((3 : ℝ) / 2) / Real.log 2 at hq
    rw [Rat.cast_def, Real.log_div (by norm_num : (3 : ℝ) ≠ 0)
      (by norm_num : (2 : ℝ) ≠ 0)] at hq
    have hden : (q.den : ℝ) ≠ 0 := by exact_mod_cast hd.ne'
    field_simp [log_two_pos.ne', hden] at hq
    rw [Nat.cast_add, hcast]
    linarith only [hq]
  have hlogs : Real.log ((3 : ℝ) ^ q.den) =
      Real.log ((2 : ℝ) ^ (q.num.toNat + q.den)) := by
    simpa only [Real.log_pow] using hlin
  have hpowers : (3 : ℝ) ^ q.den = (2 : ℝ) ^ (q.num.toNat + q.den) :=
    Real.strictMonoOn_log.injOn (show 0 < (3 : ℝ) ^ q.den by positivity)
      (show 0 < (2 : ℝ) ^ (q.num.toNat + q.den) by positivity) hlogs
  have hnat : (3 : ℕ) ^ q.den = (2 : ℕ) ^ (q.num.toNat + q.den) := by
    exact_mod_cast hpowers
  have hdiv : 3 ∣ (2 : ℕ) ^ (q.num.toNat + q.den) := by
    rw [← hnat]
    obtain ⟨d, hd'⟩ := Nat.exists_eq_succ_of_ne_zero hd.ne'
    rw [hd', pow_succ']
    exact ⟨3 ^ d, rfl⟩
  have hbad : 3 ∣ (2 : ℕ) := Nat.prime_three.dvd_of_dvd_pow hdiv
  norm_num at hbad

private theorem odd_convergent_error_pos {x : ℝ} (hx : Irrational x) {k : ℕ} (hk : Odd k) :
    0 < (convergentNumerator x k : ℝ) - (convergentDenominator x k : ℝ) * x := by
  obtain ⟨tail, htail⟩ := Option.ne_none_iff_exists'.mp
    (fun h => not_terminated hx k
      (of_terminatedAt_n_iff_succ_nth_intFractPair_stream_eq_none.mpr h))
  obtain ⟨f, hf, hf0, _⟩ := IntFractPair.succ_nth_stream_eq_some_iff.mp htail
  let g := GenContFract.of x
  have hdenR : 0 < (convergentDenominator x k : ℝ) := by
    exact_mod_cast ((pinned_convergent_bounds hx).pos k)
  have hden : 0 < g.dens k := by
    rw [← (convergent_casts hx k).2]
    exact hdenR
  have hB : (g.contsAux (k + 1)).b = g.dens k := by
    rw [den_eq_conts_b, nth_cont_eq_succ_nth_contAux]
  have hfr : 0 < f.fr :=
    lt_of_le_of_ne (IntFractPair.nth_stream_fr_nonneg hf) (Ne.symm hf0)
  have haux : 0 ≤ (g.contsAux k).b := zero_le_of_contsAux_b
  have hh : 0 < g.dens k * (f.fr⁻¹ * g.dens k + (g.contsAux k).b) :=
    mul_pos hden (add_pos_of_pos_of_nonneg (mul_pos (inv_pos.mpr hfr) hden) haux)
  have hs := sub_convs_eq hf
  change x - g.convs k =
    if f.fr = 0 then 0 else (-1 : ℝ) ^ k /
      ((g.contsAux (k + 1)).b * (f.fr⁻¹ * (g.contsAux (k + 1)).b + (g.contsAux k).b)) at hs
  rw [ite_eq_right hf0, hk.neg_one_pow, hB, conv_eq_num_div_den] at hs
  have hneg : x - g.nums k / g.dens k < 0 := by
    rw [hs]
    exact div_neg_of_neg_of_pos (by norm_num) hh
  have hscale : x * g.dens k < g.nums k :=
    (lt_div_iff₀ hden).mp (sub_neg.mp hneg)
  rw [(convergent_casts hx k).1, (convergent_casts hx k).2]
  exact sub_pos.mpr (by simpa only [mul_comm] using hscale)

structure UpperConvergent where
  r : ℕ
  s : ℕ
  u : ℤ
  v : ℤ
  r_pos : 0 < r
  s_pos : 0 < s
  bezout : u * (r : ℤ) + v * (s : ℤ) = 1
  error_pos : 0 < (s : ℝ) - (r : ℝ) * rotationAlpha
  error_le : (s : ℝ) - (r : ℝ) * rotationAlpha ≤ 1 / (r : ℝ)

theorem exists_upperConvergent (N : ℕ) : ∃ c : UpperConvergent, N ≤ c.r := by
  let q := convergentDenominator rotationAlpha
  let p := convergentNumerator rotationAlpha
  have hb := pinned_convergent_bounds irrational_rotationAlpha
  have hoddGrow (j : ℕ) : j + 1 ≤ q (2 * j + 1) := by
    induction j with
    | zero => exact hb.pos 1
    | succ j ih =>
      have hd := hb.double (2 * j + 1)
      change 2 * q (2 * j + 1) ≤ q (2 * j + 1 + 2) at hd
      rw [show 2 * j + 1 + 2 = 2 * (j + 1) + 1 by omega] at hd
      omega
  let k := 2 * N + 1
  have hk : Odd k := ⟨N, rfl⟩
  have hsign : 0 < (p k : ℝ) - (q k : ℝ) * rotationAlpha :=
    odd_convergent_error_pos irrational_rotationAlpha hk
  have hrpos : 0 < q k := hb.pos k
  have hppos : 0 < p k := by
    have hqR : 0 < (q k : ℝ) := by exact_mod_cast hrpos
    have hα : 0 < rotationAlpha := by linarith only [half_lt_rotationAlpha]
    have hpR := (mul_pos hqR hα).trans (sub_pos.mp hsign)
    exact_mod_cast hpR
  have hsCast : ((p k).toNat : ℤ) = p k := Int.toNat_of_nonneg hppos.le
  have hsCastR : ((p k).toNat : ℝ) = (p k : ℝ) := by exact_mod_cast hsCast
  have hspos : 0 < (p k).toNat := by omega
  have herr := hb.error_upper k
  change |(q k : ℝ) * rotationAlpha - (p k : ℝ)| ≤ 1 / (q (k + 1) : ℝ) at herr
  have hneg : (q k : ℝ) * rotationAlpha - (p k : ℝ) ≤ 0 := by
    linarith only [hsign]
  rw [abs_of_nonpos hneg, neg_sub] at herr
  have hqR : 0 < (q k : ℝ) := by exact_mod_cast hrpos
  have hm : (q k : ℝ) ≤ (q (k + 1) : ℝ) := by
    exact_mod_cast (hb.mono (Nat.le_succ k))
  have herror := herr.trans (one_div_le_one_div_of_le hqR hm)
  obtain ⟨u, v, huv⟩ := pinned_convergent_bezout irrational_rotationAlpha k
  change u * (-p k) + v * (q k : ℤ) = 1 at huv
  have hbez : v * (q k : ℤ) + (-u) * ((p k).toNat : ℤ) = 1 := by
    rw [hsCast]
    linarith only [huv]
  refine ⟨⟨q k, (p k).toNat, v, -u, hrpos, hspos, hbez, ?_, ?_⟩, ?_⟩
  · simpa only [hsCastR] using hsign
  · simpa only [hsCastR] using herror
  · have hg := hoddGrow N
    exact (Nat.le_succ N).trans hg

def UpperConvergent.deficit (c : UpperConvergent) : ℝ :=
  1 - upFactor ^ c.r / (2 : ℝ) ^ c.s

theorem UpperConvergent.deficit_pos_le (c : UpperConvergent) :
    0 < c.deficit ∧ c.deficit ≤ Real.log 2 / (c.r : ℝ) := by
  let z := upFactor ^ c.r / (2 : ℝ) ^ c.s
  have hz : 0 < z := by dsimp [z]; positivity
  have hl : Real.log z =
      -((c.s : ℝ) - (c.r : ℝ) * rotationAlpha) * Real.log 2 := by
    dsimp [z]
    rw [Real.log_div (by positivity : upFactor ^ c.r ≠ 0) (by positivity : (2 : ℝ) ^ c.s ≠ 0),
      Real.log_pow, Real.log_pow, rotationAlpha]
    field_simp [log_two_pos.ne']
    ring
  have hlneg : Real.log z < 0 := by
    rw [hl]
    exact mul_neg_of_neg_of_pos (neg_neg_of_pos c.error_pos) log_two_pos
  have hzlt : z < 1 := (Real.log_neg_iff hz).mp hlneg
  have hdef : c.deficit = 1 - z := rfl
  have hlog := Real.log_le_sub_one_of_pos hz
  have hc := mul_le_mul_of_nonneg_right c.error_le log_two_pos.le
  rw [hl] at hlog
  constructor
  · linarith only [hdef, hzlt]
  · have heq : 1 / (c.r : ℝ) * Real.log 2 = Real.log 2 / (c.r : ℝ) := by
      ring
    rw [heq] at hc
    linarith only [hdef, hlog, hc]

end

namespace VasilyevScale

/-- Small deficit and scalar bounds give a start interval above the threshold. -/
lemma derived_scale_estimates
    {δ s θ r B L H : ℝ}
    (hδ : 0 < δ) (hδsmall : δ ≤ 1 / 1000000)
    (hprod : s * δ ≤ (1001 / 1000) * Real.log (3 / 2))
    (hse : s * (s * θ - r) ≤ 1001 / 1000)
    (hnonneg : 0 ≤ s * θ - r)
    (hL : L = 27 / (25 * δ)) (hH : H = 109 / (100 * δ))
    (hB : B * δ < 27 / 25) :
    0 < δ ∧ δ ≤ 1 / 1000000 ∧
    s * δ ≤ (1001 / 1000) * Real.log (3 / 2) ∧
    s * (s * θ - r) ≤ 1001 / 1000 ∧
    0 ≤ s * θ - r ∧
    L > max B 2 ∧ L ≤ H ∧ H < (3 / 2) * (L - 1) := by
  have hLpos : 0 < L := by rw [hL]; positivity
  have hL2 : 2 < L := by
    rw [hL]
    apply (lt_div_iff₀ (mul_pos (by norm_num) hδ)).2
    nlinarith [hδsmall]
  have hLB : B < L := by
    rw [hL]
    apply (lt_div_iff₀ (mul_pos (by norm_num) hδ)).2
    nlinarith [hB]
  have hLH : L ≤ H := by
    rw [hL, hH]
    have : (27 : ℝ) / 25 ≤ 109 / 100 := by norm_num
    field_simp [ne_of_gt hδ]
    norm_num
  have hHL : H < (3 / 2) * (L - 1) := by
    rw [hL, hH]
    field_simp [ne_of_gt hδ]
    nlinarith [hδsmall]
  exact ⟨hδ, hδsmall, hprod, hse, hnonneg,
    (max_lt_iff.mpr ⟨hLB, hL2⟩), hLH, hHL⟩

end VasilyevScale

end D5.S1.Dynamics.Recurrence.VasilyevCyclesAndDivergence
