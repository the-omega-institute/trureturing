/- GID: D5/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry
   generality: G
   mirror-B: D5/B/S3/Analytic/Asymptotics/PrimeDigits/DigitGeometry
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Decimal digit intervals, decade scale, and Hyman’s two coefficients. -/

import Mathlib.Analysis.SpecialFunctions.Log.Base
import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

open Real Set MeasureTheory intervalIntegral
noncomputable section

namespace Hyman

def cell (d : ℕ) (j : ℤ) : Set ℝ :=
  Ico ((d : ℝ) * 10^j) ((d + 1 : ℝ) * 10^j)

def digitSet (d : ℕ) : Set ℝ := ⋃ j : ℤ, cell d j
def weight (d : ℕ) : ℝ → ℝ := (digitSet d).indicator (fun _ ↦ 1)
def K (N : ℝ) : ℕ := ⌊Real.logb 10 N⌋₊
def η (N : ℝ) : ℝ := N / (10 : ℝ)^K N

theorem digitSet_measurable (d : ℕ) : MeasurableSet (digitSet d) :=
  MeasurableSet.iUnion fun _ ↦ measurableSet_Ico

theorem weight_measurable (d : ℕ) : Measurable (weight d) :=
  measurable_const.indicator (digitSet_measurable d)

theorem weight_nonneg (d : ℕ) (z : ℝ) : 0 ≤ weight d z := by
  by_cases h : z ∈ digitSet d <;> simp [weight, h]

theorem weight_le_one (d : ℕ) (z : ℝ) : weight d z ≤ 1 := by
  by_cases h : z ∈ digitSet d <;> simp [weight, h]

theorem pow_K_bounds {N : ℝ} (hN : 1 ≤ N) :
    (10 : ℝ)^K N ≤ N ∧ N < (10 : ℝ)^(K N + 1) := by
  have hp : 0 < N := by linarith
  have hl : 0 ≤ Real.logb 10 N := Real.logb_nonneg (by norm_num) hN
  constructor
  · rw [← Real.rpow_natCast, ← Real.le_logb_iff_rpow_le (by norm_num) hp]
    exact Nat.floor_le hl
  · rw [← Real.rpow_natCast, ← Real.logb_lt_iff_lt_rpow (by norm_num) hp]
    exact_mod_cast Nat.lt_floor_add_one (Real.logb 10 N)

theorem η_bounds {N : ℝ} (hN : 1 ≤ N) : η N ∈ Ico (1 : ℝ) 10 := by
  have h := pow_K_bounds hN
  have hp : 0 < (10 : ℝ)^K N := by positivity
  refine ⟨(le_div_iff₀ hp).2 (by simpa using h.1), (div_lt_iff₀ hp).2 ?_⟩
  simpa [pow_succ, mul_comm] using h.2

theorem cell_subset_decade {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 9) (j : ℤ) :
    cell d j ⊆ Ico ((10 : ℝ)^j) ((10 : ℝ)^(j + 1)) := by
  intro x hx
  have h : 0 < (10 : ℝ)^j := zpow_pos (by norm_num) _
  change _ ≤ x ∧ x < _ at hx ⊢
  rw [zpow_add₀ (by norm_num : (10 : ℝ) ≠ 0), zpow_one]
  have h₁ : (1 : ℝ) ≤ d := by exact_mod_cast hd
  have h₂ : (d : ℝ) + 1 ≤ 10 := by exact_mod_cast (show d + 1 ≤ 10 by omega)
  constructor
  · exact (by simpa using mul_le_mul_of_nonneg_right h₁ h.le : _ ≤ _).trans hx.1
  · exact hx.2.trans_le (by simpa [mul_comm] using mul_le_mul_of_nonneg_right h₂ h.le)

theorem cell_disjoint {d : ℕ} (hd : 1 ≤ d) (hd' : d ≤ 9) :
    Pairwise (fun i j ↦ Disjoint (cell d i) (cell d j)) := by
  intro i j hij
  have aux : ∀ {a b : ℤ}, a < b → Disjoint (cell d a) (cell d b) := by
    intro a b hab
    apply Set.disjoint_left.2
    intro x ha hb
    have h₁ := cell_subset_decade hd hd' a ha
    have h₂ := cell_subset_decade hd hd' b hb
    exact (not_lt_of_ge (h₂.1.trans' (zpow_le_zpow_right₀ (by norm_num) (show a + 1 ≤ b by omega)))) h₁.2
  rcases lt_or_gt_of_ne hij with h | h
  · exact aux h
  · exact (aux h).symm

theorem digitSet_scale_iff (d : ℕ) (k : ℤ) (x : ℝ) :
    (10 : ℝ)^k * x ∈ digitSet d ↔ x ∈ digitSet d := by
  simp only [digitSet, mem_iUnion, cell, mem_Ico]
  have hp : 0 < (10 : ℝ)^k := zpow_pos (by norm_num) _
  have hshift (j : ℤ) : (10 : ℝ)^(j + k) = (10 : ℝ)^j * 10^k :=
    zpow_add₀ (by norm_num) _ _
  constructor
  · rintro ⟨j, hj, hj'⟩
    have he := hshift (j - k)
    rw [sub_add_cancel] at he
    refine ⟨j - k, ?_, ?_⟩
    · rw [he] at hj
      rwa [← mul_assoc, mul_comm ((d : ℝ) * 10 ^ (j-k)) _, mul_le_mul_iff_right₀ hp] at hj
    · rw [he] at hj'
      rwa [← mul_assoc, mul_comm ((d + 1 : ℝ) * 10 ^ (j-k)) _, mul_lt_mul_iff_right₀ hp] at hj'
  · rintro ⟨j, hj, hj'⟩
    refine ⟨j + k, ?_, ?_⟩
    · rw [hshift, ← mul_assoc, mul_comm ((d : ℝ) * 10 ^ j) _, mul_le_mul_iff_right₀ hp]
      exact hj
    · rw [hshift, ← mul_assoc, mul_comm ((d + 1 : ℝ) * 10 ^ j) _, mul_lt_mul_iff_right₀ hp]
      exact hj'

def m (s : ℝ) : ℕ := ⌊s⌋₊
def f (s : ℝ) : ℝ := s - m s
def g (d : ℕ) (s : ℝ) : ℝ := (if d < m s then 1 else 0) + (if d = m s then f s else 0)
def A (d : ℕ) : ℝ := (d + 1 : ℝ) * log (d + 1) - d * log d
def B (s : ℝ) : ℝ := s * log s - m s * log (m s)
def cDigit (d : ℕ) : ℝ := (10 / 9 - A d / log 10) / 9
def D (d : ℕ) (s : ℝ) : ℝ := 1 / 9 + g d s
def E (d : ℕ) (s : ℝ) : ℝ :=
  1 / 9 + cDigit d * log 10 + (if d < m s then 1 - A d else 0) +
    (if d = m s then f s - B s else 0)
def P (d : ℕ) (s : ℝ) : ℝ :=
  (1 + 9 * (if d < m s then 1 else 0) + 9 * (if d = m s then f s else 0)) / (9 * s)
def Φ (d : ℕ) (s : ℝ) : ℝ := P d s / log 10 * (E d s / D d s - (1 - log s))

theorem printed_P_eq (d : ℕ) (s : ℝ) : P d s = D d s / s := by
  unfold P D g
  ring

theorem g_eq_clip {d : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    g d s = min 1 (max 0 (s - d)) := by
  have h₁ : (m s : ℝ) ≤ s := Nat.floor_le hs
  have h₂ : s < (m s : ℝ) + 1 := Nat.lt_floor_add_one s
  rcases lt_trichotomy d (m s) with h | h | h
  · have hh : (d : ℝ) + 1 ≤ m s := by exact_mod_cast h
    simp [g, h, ne_of_lt h, max_eq_right (show 0 ≤ s - d by linarith),
      min_eq_left (show 1 ≤ s - d by linarith)]
  · simp [g, h, f, max_eq_right (show 0 ≤ s - m s by linarith),
      min_eq_right (show s - m s ≤ 1 by linarith)]
  · have hh : (m s : ℝ) + 1 ≤ d := by exact_mod_cast h
    simp [g, not_lt_of_ge h.le, h.ne', max_eq_left (show s - d ≤ 0 by linarith)]

def clippedEnd (d : ℕ) (s : ℝ) : ℝ := max d (min (d + 1 : ℝ) s)

theorem clippedEnd_eq {d : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    clippedEnd d s = d + g d s := by
  rw [g_eq_clip hs, clippedEnd]
  rcases le_total s d with h | h
  · rw [min_eq_right (by linarith), max_eq_left h, max_eq_left (by linarith),
      min_eq_right (by norm_num), add_zero]
  rcases le_total s ((d : ℝ) + 1) with h' | h'
  · rw [min_eq_right h', max_eq_right h, max_eq_right (by linarith),
      min_eq_right (by linarith)]
    ring
  · rw [min_eq_left h', max_eq_right (by linarith), max_eq_right (by linarith),
      min_eq_left (by linarith)]

theorem partial_log {d : ℕ} {s : ℝ} (hs : 0 ≤ s) :
    (∫ z in (d : ℝ)..clippedEnd d s, log z) =
      (if d < m s then A d - 1 else 0) + (if d = m s then B s - f s else 0) := by
  rw [integral_log]
  have h₁ : (m s : ℝ) ≤ s := Nat.floor_le hs
  have h₂ : s < (m s : ℝ) + 1 := Nat.lt_floor_add_one s
  rcases lt_trichotomy d (m s) with h | h | h
  · have hh : (d : ℝ) + 1 ≤ m s := by exact_mod_cast h
    simp [clippedEnd, min_eq_left ((show (d : ℝ) + 1 ≤ m s from hh).trans h₁),
      A, h, h.ne]
    ring
  · subst d
    simp [clippedEnd, min_eq_right h₂.le, max_eq_right h₁, B, f]
    ring
  · have hh : (m s : ℝ) + 1 ≤ d := by exact_mod_cast h
    have hl : s ≤ d := by linarith
    simp [clippedEnd, min_eq_right (show s ≤ (d : ℝ) + 1 by linarith),
      max_eq_left hl, h.ne', not_lt_of_ge h.le]

end Hyman
