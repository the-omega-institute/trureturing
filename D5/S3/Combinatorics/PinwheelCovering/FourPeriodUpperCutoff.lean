/- GID: D5/S3/Combinatorics/PinwheelCovering/FourPeriodUpperCutoff
   generality: G
   mirror-B: D5/B/S3/Combinatorics/PinwheelCovering/FourPeriodUpperCutoff
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Algebra.Order.Floor.Div]
   utility: none
   digest: Four-period sufficiency for a small second period and a large third period. -/

import D5.S3.Combinatorics.PinwheelCovering.TeamDensity
import Mathlib.Tactic.FinCases

/-! Two balanced folds give the four-period upper bound when the tail periods are at least 35
and the second original period is at most 14. -/

namespace D5.S3.Combinatorics.PinwheelCovering

private def tailSlope (a qb x y : ℕ) : ℚ :=
  (((a - x) * (qb - y) : ℕ) : ℚ) / (a * qb)

private def tailError (a qb y : ℕ) : ℚ :=
  ((((a - 1) * (qb - y) + a * (qb - 1)) : ℕ) : ℚ) / (a * qb)

private def tailShare (a b x y : ℕ) : ℚ :=
  139 / 120 - (x : ℚ) / a - (y : ℚ) / b

set_option maxRecDepth 4096 in
set_option maxHeartbeats 0 in
private theorem prefix_slack (b : Fin 15) :
    ∀ a x y : Fin 15, 2 ≤ a.val → a.val < b.val → 0 < x.val → x.val < a.val →
      let qb := (b.val * (a.val - x.val)) ⌈/⌉ a.val
      0 < y.val → y.val < qb →
      (9 / 280 : ℚ) ≤ tailShare a.val b.val x.val y.val -
        (tailSlope a.val qb x.val y.val + tailError a.val qb y.val / 35) := by
  fin_cases b <;> decide +kernel

private theorem twice_folded_ratio {a qb x y n : ℕ} (ha : 0 < a) (hqb : 0 < qb)
    (hn : 35 ≤ n) :
    let q := (((n * (a - x)) ⌈/⌉ a) * (qb - y)) ⌈/⌉ qb
    (q : ℚ) / n ≤ tailSlope a qb x y + tailError a qb y / 35 := by
  intro q
  have haQ : (0 : ℚ) < a := by exact_mod_cast ha
  have hqbQ : (0 : ℚ) < qb := by exact_mod_cast hqb
  have hnQ : (0 : ℚ) < n := by exact_mod_cast (show 0 < n by omega)
  have hn35 : (35 : ℚ) ≤ n := by exact_mod_cast hn
  have hremainder : 0 ≤ tailError a qb y := by unfold tailError; positivity
  have hscale : tailError a qb y ≤ (tailError a qb y / 35) * n := by
    have h := mul_le_mul_of_nonneg_left hn35
      (show 0 ≤ tailError a qb y / 35 from div_nonneg hremainder (by norm_num))
    linarith
  have hcast : (a : ℚ) * qb * q ≤ (n : ℚ) * ((a - x : ℕ) : ℚ) * ((qb - y : ℕ) : ℚ) +
      ((a - 1 : ℕ) : ℚ) * ((qb - y : ℕ) : ℚ) + (a : ℚ) * ((qb - 1 : ℕ) : ℚ) := by
    exact_mod_cast mul_two_folds_le (a - x) (qb - y) ha hqb n
  have hbound : (q : ℚ) ≤ (n : ℚ) * tailSlope a qb x y + tailError a qb y := by
    calc
      (q : ℚ) ≤ ((n : ℚ) * ((a - x : ℕ) : ℚ) * ((qb - y : ℕ) : ℚ) +
          ((a - 1 : ℕ) : ℚ) * ((qb - y : ℕ) : ℚ) + (a : ℚ) * ((qb - 1 : ℕ) : ℚ)) /
          ((a : ℚ) * qb) := (le_div_iff₀ (mul_pos haQ hqbQ)).2
            (by simpa only [mul_comm (q : ℚ)] using hcast)
      _ = _ := by unfold tailSlope tailError; push_cast; ring
  apply (div_le_iff₀ hnQ).2
  linarith

/-- At density at least 139/120, two nonempty teams with periods a < b ≤ 14
and at most two further distinct values, all at least 35, admit an integer-slot schedule. -/
theorem cover_of_second_period_le_fourteen_of_tail_ge_thirty_five {β : Type*} [Fintype β]
    {a b x y : ℕ} (hab : a < b) (hb14 : b ≤ 14) (hx : 0 < x) (hy : 0 < y) (p : β → ℕ)
    (hp : ∀ i, 35 ≤ p i) (hcard : (Finset.univ.image p).card ≤ 2)
    (hd : (139 / 120 : ℚ) ≤ density
      (Sum.elim (fun _ : Fin x => a) (Sum.elim (fun _ : Fin y => b) p))) :
    Schedulable (Sum.elim (fun _ : Fin x => a) (Sum.elim (fun _ : Fin y => b) p)) := by
  apply cover_by_two_folds hx hy p
  intro hxa hyb
  let qb := (b * (a - x)) ⌈/⌉ a
  let f (n : ℕ) := (((n * (a - x)) ⌈/⌉ a) * (qb - y)) ⌈/⌉ qb
  have ha := hx.trans hxa
  have hb := ha.trans hab
  have hqb : 0 < qb := foldPeriod_pos hxa hb
  have hqb_le : qb ≤ b := (ceilDiv_le_iff_le_mul ha).2 (by
    simpa only [mul_comm a b] using Nat.mul_le_mul_left b (Nat.sub_le a x))
  have hr : (9 / 280 : ℚ) ≤ tailShare a b x y -
      (tailSlope a qb x y + tailError a qb y / 35) :=
    prefix_slack ⟨b, by omega⟩ ⟨a, by omega⟩ ⟨x, by omega⟩ ⟨y, by omega⟩
      (show 2 ≤ a by omega) hab hx hxa hy hyb
  have hs : 0 ≤ tailSlope a qb x y + tailError a qb y / 35 := by
    unfold tailSlope tailError
    positivity
  have hrpos : 0 < tailShare a b x y := by linarith
  have hf (i : β) : 0 < f (p i) :=
    foldPeriod_pos hyb (foldPeriod_pos hxa (by have := hp i; omega))
  have htail : density p ≤ tailShare a b x y * density (f ∘ p) := by
    unfold density
    rw [Finset.mul_sum]
    apply Finset.sum_le_sum
    intro i _
    have hpi : (0 : ℚ) < p i := by exact_mod_cast (show 0 < p i by have := hp i; omega)
    have hi : (0 : ℚ) < f (p i) := by exact_mod_cast hf i
    change 1 / (p i : ℚ) ≤ tailShare a b x y * (1 / (f (p i) : ℚ))
    rw [← div_eq_mul_one_div, le_div_iff₀ hi, one_div_mul_eq_div]
    exact (twice_folded_ratio ha hqb (x := x) (y := y) (hp i)).trans (by linarith)
  change Schedulable (f ∘ p)
  apply cover_of_two_periods _ hf
  · change (Finset.univ.image (f ∘ p)).card ≤ 2
    rw [← Finset.image_image]
    exact Finset.card_image_le.trans hcard
  · rw [density_sum_team, density_sum_team] at hd
    have hshare : tailShare a b x y ≤ density p := by unfold tailShare; linarith
    have h := hshare.trans htail
    by_contra! hlt
    change density (f ∘ p) < 1 at hlt
    have hlt' := mul_lt_mul_of_pos_left hlt hrpos
    linarith

end D5.S3.Combinatorics.PinwheelCovering
