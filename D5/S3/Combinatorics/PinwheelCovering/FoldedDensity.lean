/- GID: D5/S3/Combinatorics/PinwheelCovering/FoldedDensity
   generality: G
   mirror-B: D5/B/S3/Combinatorics/PinwheelCovering/FoldedDensity
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.Order.Floor.Div]
   utility: none
   digest: Density loss and ceiling composition for balanced team folds. -/

import D5.S3.Combinatorics.PinwheelCovering.Folding
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Tactic.Positivity

/-! Density bounds on the residual periods of balanced folds in pinwheel covering. -/

namespace D5.S3.Combinatorics.PinwheelCovering

open scoped BigOperators

universe u

/-- Density counts the reciprocal period once for each agent. -/
def density {β : Type*} [Fintype β] (p : β → ℕ) : ℚ :=
  ∑ i, 1 / (p i : ℚ)

theorem mul_ceilDiv_le_add_pred (n : ℕ) {a : ℕ} (ha : 0 < a) :
    a * (n ⌈/⌉ a) ≤ n + (a - 1) := by
  rw [Nat.ceilDiv_eq_add_pred_div, Nat.add_sub_assoc (by omega : 1 ≤ a), mul_comm]
  exact Nat.div_mul_le_self _ _

theorem foldPeriod_pos {a x n : ℕ} (hxa : x < a) (hn : 0 < n) :
    0 < (n * (a - x)) ⌈/⌉ a := by
  apply Nat.pos_of_ne_zero
  intro hzero
  have h : n * (a - x) ≤ a * ((n * (a - x)) ⌈/⌉ a) :=
    le_smul_ceilDiv (Nat.zero_le x |>.trans_lt hxa)
  rw [hzero, mul_zero] at h
  exact (not_lt_of_ge h) (Nat.mul_pos hn (Nat.sub_pos_of_lt hxa))

/-- The balanced fold bounds the total original density for any finite residual family.
Agent labels are unchanged even when their periods coincide after rounding. -/
theorem density_le_folded {β : Type*} [Fintype β] {a x b : ℕ}
    (hx : 0 < x) (hxa : x < a) (hb : 0 < b) (p : β → ℕ) (hp : ∀ i, b ≤ p i) :
    let τ : ℚ := ((a - x : ℕ) : ℚ) / a
    density (Sum.elim (fun _ : Fin x => a) p) ≤
      1 - τ + (τ + 1 / (b : ℚ)) * density (fun i => (p i * (a - x)) ⌈/⌉ a) := by
  dsimp only
  have ha : 0 < a := hx.trans hxa
  have haQ : (0 : ℚ) < a := by exact_mod_cast ha
  have hbQ : (0 : ℚ) < b := by exact_mod_cast hb
  have hteam : (x : ℚ) / a = 1 - ((a - x : ℕ) : ℚ) / a := by
    rw [Nat.cast_sub hxa.le, sub_div, div_self haQ.ne', sub_sub_cancel]
  have htail : density p ≤ (((a - x : ℕ) : ℚ) / a + 1 / (b : ℚ)) *
      density (fun i => (p i * (a - x)) ⌈/⌉ a) := by
    unfold density
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    let q := (p i * (a - x)) ⌈/⌉ a
    have hpi : 0 < p i := hb.trans_le (hp i)
    have hpiQ : (0 : ℚ) < p i := by exact_mod_cast hpi
    have hqQ : (0 : ℚ) < q := by exact_mod_cast foldPeriod_pos hxa hpi
    have hround : (a : ℚ) * q ≤ (p i : ℚ) * ((a - x : ℕ) : ℚ) + a := by
      exact_mod_cast (mul_ceilDiv_le_add_pred (p i * (a - x)) ha).trans
        (Nat.add_le_add_left (Nat.sub_le a 1) _)
    have hrecip : (1 : ℚ) / p i ≤ 1 / b := by
      exact one_div_le_one_div_of_le hbQ (by exact_mod_cast hp i)
    change (1 : ℚ) / p i ≤ (((a - x : ℕ) : ℚ) / a + 1 / b) * (1 / q)
    rw [← div_eq_mul_one_div, le_div_iff₀ hqQ, one_div_mul_eq_div]
    calc
      (q : ℚ) / p i ≤ ((a - x : ℕ) : ℚ) / a + 1 / p i := by
        calc
          (q : ℚ) / p i ≤ (((p i : ℚ) * ((a - x : ℕ) : ℚ) + a) / a) / p i :=
            div_le_div_of_nonneg_right
              ((le_div_iff₀ haQ).2 (by simpa [mul_comm] using hround)) hpiQ.le
          _ = _ := by
            rw [add_div, mul_div_assoc, div_self haQ.ne', add_div, mul_comm (p i : ℚ),
              mul_div_cancel_right₀ _ hpiQ.ne']
      _ ≤ _ := add_le_add_right hrecip _
  rw [← hteam]
  simpa only [density, Fintype.sum_sum_type, Sum.elim_inl, Sum.elim_inr, Finset.sum_const,
    Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, div_eq_mul_inv, one_mul] using
    add_le_add_right htail ((x : ℚ) / a)

/-- The upper half of Jalan's three-period threshold, stated on the integer-slot calendar. -/
def ThreePeriodThreshold : Prop :=
  ∀ {β : Type u} [Fintype β] (p : β → ℕ), (∀ i, 0 < p i) →
    (Finset.univ.image p).card ≤ 3 → (13 / 12 : ℚ) ≤ density p → Schedulable p

/-- A first balanced fold handles the large second-period range at density `139/120`,
conditional on the upper bound for at most three distinct periods. -/
theorem cover_of_second_period_ge_fifteen {β : Type u} [Fintype β] {a x : ℕ}
    (hthree : ThreePeriodThreshold.{u}) (hx : 0 < x) (hxa : x < a) (p : β → ℕ)
    (hp : ∀ i, 15 ≤ p i) (hcard : (Finset.univ.image p).card ≤ 3)
    (hdensity : (139 / 120 : ℚ) ≤ density (Sum.elim (fun _ : Fin x => a) p)) :
    Schedulable (Sum.elim (fun _ : Fin x => a) p) := by
  let foldPeriod (n : ℕ) := (n * (a - x)) ⌈/⌉ a
  let τ : ℚ := ((a - x : ℕ) : ℚ) / a
  have ha : 0 < a := hx.trans hxa
  have hτ : 0 ≤ τ := by dsimp [τ]; positivity
  have hτle : τ ≤ 1 := (div_le_one (by exact_mod_cast ha)).2 (by
    exact_mod_cast Nat.sub_le a x)
  have hfold := density_le_folded hx hxa (by decide : 0 < 15) p hp
  change density (Sum.elim (fun _ : Fin x => a) p) ≤
    1 - τ + (τ + 1 / 15) * density (foldPeriod ∘ p) at hfold
  apply fold_team hx hxa p
  change Schedulable (foldPeriod ∘ p)
  apply hthree (foldPeriod ∘ p)
  · intro i
    exact foldPeriod_pos hxa ((by decide : 0 < 15).trans_le (hp i))
  · rw [← Finset.image_image]
    exact Finset.card_image_le.trans hcard
  · by_contra! hlt
    have hgap := mul_le_mul_of_nonneg_left hlt.le (show 0 ≤ τ + 1 / 15 by positivity)
    linarith only [hdensity, hfold, hgap, hτle]

/-- Scaling two rounded folds by their denominators gives an affine upper bound. -/
theorem mul_two_folds_le (r s : ℕ) {a c : ℕ} (ha : 0 < a) (hc : 0 < c) (n : ℕ) :
    let q₁ := (n * r) ⌈/⌉ a
    let q₂ := (q₁ * s) ⌈/⌉ c
    a * c * q₂ ≤ n * r * s + (a - 1) * s + a * (c - 1) := by
  intro q₁ q₂
  have h₁ : a * q₁ ≤ n * r + (a - 1) := mul_ceilDiv_le_add_pred _ ha
  have h₂ : c * q₂ ≤ q₁ * s + (c - 1) := mul_ceilDiv_le_add_pred _ hc
  calc
    a * c * q₂ = a * (c * q₂) := by ring
    _ ≤ a * (q₁ * s + (c - 1)) := Nat.mul_le_mul_left a h₂
    _ = a * q₁ * s + a * (c - 1) := by ring
    _ ≤ (n * r + (a - 1)) * s + a * (c - 1) :=
      Nat.add_le_add_right (Nat.mul_le_mul_right s h₁) _
    _ = _ := by ring

/-- Three successive ceiling folds of a tail period are bounded by one ceiling
of an affine function. The numerator includes only the first two rounding errors,
each at most its denominator minus one. -/
theorem ceilDiv_three_folds_le (r s t : ℕ) {a c f : ℕ}
    (ha : 0 < a) (hc : 0 < c) (hf : 0 < f) (n : ℕ) :
    let q₁ := (n * r) ⌈/⌉ a
    let q₂ := (q₁ * s) ⌈/⌉ c
    (q₂ * t) ⌈/⌉ f ≤
      (n * r * s * t + (a - 1) * s * t + a * (c - 1) * t) ⌈/⌉ (a * c * f) := by
  intro q₁ q₂
  have hac := Nat.mul_pos ha hc
  have hscaled := mul_two_folds_le r s ha hc n
  apply (ceilDiv_le_iff_le_mul hf).2
  apply Nat.le_of_mul_le_mul_left _ hac
  calc
    a * c * (q₂ * t) = (a * c * q₂) * t := by ring
    _ ≤ (n * r * s + (a - 1) * s + a * (c - 1)) * t := Nat.mul_le_mul_right t hscaled
    _ = n * r * s * t + (a - 1) * s * t + a * (c - 1) * t := by ring
    _ ≤ _ := by rw [← mul_assoc]; exact le_smul_ceilDiv (Nat.mul_pos hac hf)

end D5.S3.Combinatorics.PinwheelCovering
