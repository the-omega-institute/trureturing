module

public import Mathlib.MeasureTheory.Measure.Lebesgue.Basic
import D5.S3.Arith.Robin.PriceRecord.FirstAxisIntervalCover
import Mathlib.Tactic.Positivity

/-! Lebesgue outer bounds for finitely many integer strips on a phase interval. -/

set_option autoImplicit false

namespace D5.S3.Arith.Robin.PriceRecord.FirstAxisStripVolume

open Set MeasureTheory
open scoped BigOperators

/-- Count the strips for each denominator, then use the lower phase speed to bound their total length. -/
public theorem volume_integer_strips_le
    {a b m M r : ℝ} {f : ℝ → ℝ} (hab : a ≤ b) (hm : 0 < m) (hM : 0 ≤ M) (hr : 0 ≤ r)
    (H : ℕ)
    (hspeed : ∀ ⦃x y : ℝ⦄, x ∈ Icc a b → y ∈ Icc a b → x ≤ y →
      m * (y - x) ≤ f x - f y ∧ f x - f y ≤ M * (y - x)) :
    volume {x | x ∈ Icc a b ∧ ∃ h : ℕ, 1 ≤ h ∧ h ≤ H ∧
      ∃ p : ℤ, |(h : ℝ) * f x - p| ≤ r} ≤
      ENNReal.ofReal ((H : ℝ) * ((H : ℝ) * M * (b - a) + 2 * r + 1) * (2 * r / m)) := by
  obtain ⟨P, left, hP⟩ := ClockLocalization.integerStripIntervalCover a b hab f m M r hm hM hr H hspeed
  let S : Finset ℕ := Finset.Icc 1 H
  let C : ℝ := (H : ℝ) * M * (b - a) + 2 * r + 1
  let W : ℝ := 2 * r / m
  let interval (h : ℕ) (p : ℤ) := Icc (left h p) (left h p + 2 * r / ((h : ℝ) * m))
  have hsub : {x | x ∈ Icc a b ∧ ∃ h : ℕ, 1 ≤ h ∧ h ≤ H ∧
      ∃ p : ℤ, |(h : ℝ) * f x - p| ≤ r} ⊆ ⋃ h ∈ S, ⋃ p ∈ P h, interval h p := by
    rintro x ⟨hx, h, h₁, hH, p, hp⟩
    obtain ⟨_, hmem, hcover⟩ := hP h h₁ hH
    apply mem_iUnion₂.mpr
    refine ⟨h, Finset.mem_Icc.mpr ⟨h₁, hH⟩, ?_⟩
    exact mem_iUnion₂.mpr ⟨p, (hmem p).mpr ⟨x, hx, hp⟩, hcover p x hx hp⟩
  have hC : 0 ≤ C := by dsimp [C]; positivity
  have hW : 0 ≤ W := by dsimp [W]; positivity
  have hlength (h : ℕ) (p : ℤ) (h₁ : 1 ≤ h) :
      volume (interval h p) ≤ ENNReal.ofReal W := by
    have hh : (1 : ℝ) ≤ h := by exact_mod_cast h₁
    have hprod := le_mul_of_one_le_left hm.le hh
    dsimp only [interval, W]
    rw [Real.volume_Icc, add_sub_cancel_left]
    exact ENNReal.ofReal_le_ofReal (div_le_div_of_nonneg_left (by positivity) hm hprod)
  have hcardS : (S.card : ℝ) ≤ H := by
    have hsubset : S ⊆ Finset.range (H + 1) := by
      intro h hh
      exact Finset.mem_range.mpr (Nat.lt_succ_of_le (Finset.mem_Icc.mp hh).2)
    have heq : S = (Finset.range (H + 1)).erase 0 := by
      ext h
      simp only [S, Finset.mem_Icc, Finset.mem_erase, Finset.mem_range]
      omega
    have hzero : 0 ∈ Finset.range (H + 1) := Finset.mem_range.mpr (Nat.zero_lt_succ H)
    rw [heq, Finset.card_erase_of_mem hzero, Finset.card_range, Nat.add_sub_cancel]
  have hone (h : ℕ) (hh : h ∈ S) :
      volume (⋃ p ∈ P h, interval h p) ≤ ENNReal.ofReal (C * W) := by
    have hs := Finset.mem_Icc.mp hh
    calc
      _ ≤ ∑ p ∈ P h, volume (interval h p) := measure_biUnion_finset_le (P h) (interval h)
      _ ≤ ∑ _p ∈ P h, ENNReal.ofReal W := Finset.sum_le_sum fun p _ => hlength h p hs.1
      _ = ENNReal.ofReal (((P h).card : ℝ) * W) := by
        rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _),
          ENNReal.ofReal_natCast]
      _ ≤ _ := ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right (hP h hs.1 hs.2).1 hW)
  calc
    _ ≤ volume (⋃ h ∈ S, ⋃ p ∈ P h, interval h p) := measure_mono hsub
    _ ≤ ∑ h ∈ S, volume (⋃ p ∈ P h, interval h p) := measure_biUnion_finset_le _ _
    _ ≤ ∑ _h ∈ S, ENNReal.ofReal (C * W) := Finset.sum_le_sum hone
    _ = ENNReal.ofReal ((S.card : ℝ) * (C * W)) := by
      rw [Finset.sum_const, nsmul_eq_mul, ENNReal.ofReal_mul (Nat.cast_nonneg _), ENNReal.ofReal_natCast]
    _ ≤ _ := by
      change ENNReal.ofReal ((S.card : ℝ) * (C * W)) ≤ ENNReal.ofReal ((H : ℝ) * C * W)
      rw [mul_assoc]
      exact ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_right hcardS (mul_nonneg hC hW))

end D5.S3.Arith.Robin.PriceRecord.FirstAxisStripVolume
