/- GID: D5/S3/Combinatorics/Compositions/BlecherIlluminationLimit
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Compositions/BlecherIlluminationLimit
   mirror-E: none(waiver:symbolic-composition-proof)
   anchors: [lake/module/D5.S3.Combinatorics.Compositions.BlecherIlluminationCounts, lake/module/D5.S3.Combinatorics.Compositions.BlecherIlluminationBounds]
   utility: none
   digest: The normalized northwest-lit cell count tends to three eighths. -/

import D5.S3.Combinatorics.Compositions.BlecherIlluminationCounts
import D5.S3.Combinatorics.Compositions.BlecherIlluminationBounds
import Mathlib.Analysis.SpecificLimits.Basic
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

open Filter
open scoped Topology

namespace BlecherIllumination

/-- Finite bounds for the normalized count of northwest-illuminated cells. -/
theorem totalCells_normalized_bounds (n : ℕ) (hn : 3 ≤ n) :
    (3 : ℝ) / 8 - 1 / (8 * n) ≤ (totalCells n : ℝ) / (n * 2 ^ (n - 1)) ∧
      (totalCells n : ℝ) / (n * 2 ^ (n - 1)) ≤ (3 : ℝ) / 8 + 27 / (8 * n) := by
  obtain ⟨k, rfl⟩ : ∃ k : ℕ, n = k + 3 := ⟨n - 3, by omega⟩
  let scale : ℝ := 2 ^ k
  have hscale : 0 < scale := by dsimp [scale]; positivity
  have hweight : 0 < (k : ℝ) + 3 := by positivity
  have hdenom : 0 < 4 * ((k : ℝ) + 3) := by positivity
  have hpowLarge : (2 : ℝ) ^ (k + 3 - 1) = scale * 4 := by
    rw [show k + 3 - 1 = k + 2 by omega, pow_add]
    norm_num [scale]
  have hpowMiddle : (2 : ℝ) ^ (k + 2 - 1) = scale * 2 := by
    rw [show k + 2 - 1 = k + 1 by omega, pow_succ]
  have hpowSmall : (2 : ℝ) ^ (k + 1 - 1) = scale := by
    rw [Nat.add_sub_cancel]
  obtain ⟨hlargeLower, hlargeUpper⟩ := totalNodes_normalized_bounds (k + 3) (by omega)
  obtain ⟨hmiddleLower, hmiddleUpper⟩ := totalNodes_normalized_bounds (k + 2) (by omega)
  obtain ⟨hsmallLower, hsmallUpper⟩ := totalNodes_normalized_bounds (k + 1) (by omega)
  simp only [hpowLarge, Nat.cast_add, Nat.cast_ofNat] at hlargeLower hlargeUpper
  simp only [hpowMiddle, Nat.cast_add, Nat.cast_ofNat] at hmiddleLower hmiddleUpper
  simp only [hpowSmall, Nat.cast_add, Nat.cast_one] at hsmallLower hsmallUpper
  have hidentityNat : totalCells (k + 3) + totalNodes (k + 2) =
      totalNodes (k + 3) + totalNodes (k + 1) + 2 ^ (k + 1) := by
    simpa only [Nat.add_assoc, Nat.reduceAdd] using totalCells_add_totalNodes_succ (k + 1)
  have hidentity : (totalCells (k + 3) : ℝ) + (totalNodes (k + 2) : ℝ) =
      (totalNodes (k + 3) : ℝ) + (totalNodes (k + 1) : ℝ) + scale * 2 := by
    calc
      _ = (totalNodes (k + 3) : ℝ) + (totalNodes (k + 1) : ℝ) + 2 ^ (k + 1) := by
        exact_mod_cast hidentityNat
      _ = _ := by rw [pow_succ]
  have hlarge : (totalNodes (k + 3) : ℝ) / (scale * 4) * 4 =
      (totalNodes (k + 3) : ℝ) / scale := by
    rw [← div_div, div_mul_cancel₀ _ (by norm_num)]
  have hmiddle : (totalNodes (k + 2) : ℝ) / (scale * 2) * 2 =
      (totalNodes (k + 2) : ℝ) / scale := by
    rw [← div_div, div_mul_cancel₀ _ (by norm_num)]
  -- Divide the additive identity by the scale at the smallest weight.
  have hscaled := congrArg (fun x : ℝ => x / scale) hidentity
  rw [add_div, add_div, add_div, mul_comm scale 2, mul_div_cancel_right₀ _ hscale.ne',
    ← hlarge, ← hmiddle] at hscaled
  have hnormalize :
      (totalCells (k + 3) : ℝ) / ((k + 3 : ℕ) * 2 ^ (k + 3 - 1)) =
        ((totalCells (k + 3) : ℝ) / scale) / (4 * ((k : ℝ) + 3)) := by
    rw [hpowLarge, Nat.cast_add, Nat.cast_ofNat, div_div]
    congr 1
    ring
  have hlower : ((3 : ℝ) / 8 - 1 / (8 * ((k : ℝ) + 3))) * (4 * ((k : ℝ) + 3)) =
      3 / 2 * ((k : ℝ) + 3) - 1 / 2 := by
    field_simp [hweight.ne']
    ring
  have hupper : ((3 : ℝ) / 8 + 27 / (8 * ((k : ℝ) + 3))) * (4 * ((k : ℝ) + 3)) =
      3 / 2 * ((k : ℝ) + 3) + 27 / 2 := by
    field_simp [hweight.ne']
    ring
  rw [hnormalize, Nat.cast_add, Nat.cast_ofNat]
  constructor
  · apply (le_div_iff₀ hdenom).2
    rw [hlower]
    linarith only [hscaled, hlargeLower, hmiddleUpper, hsmallLower]
  · apply (div_le_iff₀ hdenom).2
    rw [hupper]
    linarith only [hscaled, hlargeUpper, hmiddleLower, hsmallUpper]

/-- Blecher–Knopfmacher–Mays Conjecture 32 (#41679). -/
theorem totalCells_normalized_tendsto :
    Tendsto (fun n : ℕ => (totalCells n : ℝ) / (n * 2 ^ (n - 1))) atTop (𝓝 (3 / 8 : ℝ)) := by
  have hconst : Tendsto (fun _ : ℕ => (3 / 8 : ℝ)) atTop (𝓝 (3 / 8 : ℝ)) :=
    tendsto_const_nhds
  have hlower :
      Tendsto (fun n : ℕ => (3 : ℝ) / 8 - 1 / (8 * n)) atTop (𝓝 (3 / 8 : ℝ)) := by
    simpa only [div_div, sub_zero] using
      hconst.sub (tendsto_const_div_atTop_nhds_zero_nat (1 / 8 : ℝ))
  have hupper :
      Tendsto (fun n : ℕ => (3 : ℝ) / 8 + 27 / (8 * n)) atTop (𝓝 (3 / 8 : ℝ)) := by
    simpa only [div_div, add_zero] using
      hconst.add (tendsto_const_div_atTop_nhds_zero_nat (27 / 8 : ℝ))
  exact tendsto_of_tendsto_of_tendsto_of_le_of_le' hlower hupper
    ((eventually_ge_atTop 3).mono fun n hn => (totalCells_normalized_bounds n hn).1)
    ((eventually_ge_atTop 3).mono fun n hn => (totalCells_normalized_bounds n hn).2)

end BlecherIllumination
