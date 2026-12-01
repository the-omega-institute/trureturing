module

public import D5.S3.Arith.Robin.PriceRecord.FirstAxisStripVolume
import Mathlib.MeasureTheory.OuterMeasure.BorelCantelli
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! Almost-everywhere localization for summably narrow integer strips. -/

set_option autoImplicit false

namespace D5.S3.Arith.Robin.PriceRecord.FirstAxisStripBorelCantelli

open Set Filter MeasureTheory
open D5.S3.Arith.Robin.PriceRecord.FirstAxisStripVolume
open scoped ENNReal

/-- An eventual exponential majorant for the ratio of strip width to squared
phase scale is enough to exclude infinitely many visits almost everywhere. -/
public theorem volume_frequently_integer_strips_eq_zero
    {a b c C Hmax rmax : ℝ} (hab : a ≤ b) (hc : 0 < c) (hC : 0 ≤ C)
    (hHmax : 0 ≤ Hmax) (hrmax : 0 ≤ rmax)
    (f : ℕ → ℝ → ℝ) (σ r majorant : ℕ → ℝ) (H : ℕ → ℕ)
    (hsum : Summable majorant) (hnonneg : ∀ e, 0 ≤ majorant e)
    (hbound : ∀ᶠ e : ℕ in atTop,
      0 < σ e ∧ 0 ≤ r e ∧ r e ≤ rmax ∧ (H e : ℝ) * σ e ≤ Hmax ∧
        r e ≤ majorant e * σ e ^ 2 ∧
        ∀ ⦃x y : ℝ⦄, x ∈ Icc a b → y ∈ Icc a b → x ≤ y →
          (c * σ e) * (y - x) ≤ f e x - f e y ∧
          f e x - f e y ≤ (C * σ e) * (y - x)) :
    volume {x : ℝ | ∃ᶠ e : ℕ in atTop, x ∈ Icc a b ∧
      ∃ h : ℕ, 1 ≤ h ∧ h ≤ H e ∧ ∃ p : ℤ, |(h : ℝ) * f e x - p| ≤ r e} = 0 := by
  let Bad (e : ℕ) : Set ℝ := {x | x ∈ Icc a b ∧
    ∃ h : ℕ, 1 ≤ h ∧ h ≤ H e ∧ ∃ p : ℤ, |(h : ℝ) * f e x - p| ≤ r e}
  let J := (Hmax * C * (b - a) + 2 * rmax + 1) * 2 * Hmax / c
  have hJ : 0 ≤ J := by
    dsimp only [J]
    have := sub_nonneg.mpr hab
    positivity
  obtain ⟨N, hN⟩ := eventually_atTop.mp hbound
  let B (e : ℕ) : Set ℝ := if N ≤ e then Bad e else ∅
  have hV (e : ℕ) : volume (B e) ≤ ENNReal.ofReal (J * majorant e) := by
    by_cases he : N ≤ e
    · have ⟨hs, hr, hrb, hhs, hmajor, hspeed⟩ := hN e he
      have hms : 0 < c * σ e := mul_pos hc hs
      have hMs : 0 ≤ C * σ e := mul_nonneg hC hs.le
      have hmeasure := volume_integer_strips_le (f := f e) hab hms hMs hr (H e) hspeed
      have hcount : (H e : ℝ) * (C * σ e) * (b - a) + 2 * r e + 1 ≤
          Hmax * C * (b - a) + 2 * rmax + 1 := by
        have ht := mul_le_mul_of_nonneg_right hhs (mul_nonneg hC (sub_nonneg.mpr hab))
        nlinarith only [ht, hrb]
      have hcnt0 : 0 ≤ Hmax * C * (b - a) + 2 * rmax + 1 := by
        have := sub_nonneg.mpr hab
        positivity
      have hwidth : 2 * r e / (c * σ e) ≤ 2 * majorant e * σ e / c := calc
        _ ≤ 2 * (majorant e * σ e ^ 2) / (c * σ e) :=
          div_le_div_of_nonneg_right (mul_le_mul_of_nonneg_left hmajor (by norm_num)) hms.le
        _ = _ := by field_simp [hc.ne', hs.ne'] <;> ring
      have hprod1 := mul_le_mul_of_nonneg_left hcount (Nat.cast_nonneg (H e) : (0 : ℝ) ≤ H e)
      have hprod2 := mul_le_mul (hprod1) hwidth
        (div_nonneg (mul_nonneg (by norm_num) hr) hms.le)
        (mul_nonneg (Nat.cast_nonneg _) hcnt0)
      have hz : 0 ≤ (Hmax * C * (b - a) + 2 * rmax + 1) * (2 * majorant e / c) := by
        exact mul_nonneg hcnt0 (div_nonneg (mul_nonneg (by norm_num) (hnonneg e)) hc.le)
      have hprod3 := mul_le_mul_of_nonneg_right hhs hz
      have heq : (H e : ℝ) * (Hmax * C * (b - a) + 2 * rmax + 1) *
          (2 * majorant e * σ e / c) =
          ((H e : ℝ) * σ e) * ((Hmax * C * (b - a) + 2 * rmax + 1) *
            (2 * majorant e / c)) := by ring
      have hfinal : (H e : ℝ) * ((H e : ℝ) * (C * σ e) * (b - a) + 2 * r e + 1) *
          (2 * r e / (c * σ e)) ≤ J * majorant e := calc
        _ ≤ _ := hprod2
        _ ≤ Hmax * ((Hmax * C * (b - a) + 2 * rmax + 1) * (2 * majorant e / c)) := by
          rw [heq]
          exact hprod3
        _ = _ := by dsimp [J]; ring
      simpa only [B, if_pos he] using hmeasure.trans (ENNReal.ofReal_le_ofReal hfinal)
    · simp [B, he]
  have hsJ : Summable (fun e => J * majorant e) := hsum.mul_left J
  have htop : (∑' e, volume (B e)) < ∞ :=
    (ENNReal.tsum_le_tsum hV).trans_lt hsJ.tsum_ofReal_lt_top
  have hzero := measure_setOfPred_frequently_eq_zero (μ := volume)
    (p := fun e x => x ∈ B e) htop.ne
  apply le_antisymm _ bot_le
  refine (measure_mono ?_).trans_eq hzero
  intro x hx
  change ∃ᶠ e : ℕ in atTop, x ∈ Bad e at hx
  change ∃ᶠ e : ℕ in atTop, x ∈ B e
  exact (hx.and_eventually (eventually_ge_atTop N)).mono fun e he => by
    simpa only [B, if_pos he.2] using he.1

end D5.S3.Arith.Robin.PriceRecord.FirstAxisStripBorelCantelli
