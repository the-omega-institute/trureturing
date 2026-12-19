/- GID: D5/S3/Quantum/Measurement/Interferometry/StressLabelledRamsey
   generality: G
   mirror-B: D5/B/S3/Quantum/Measurement/Interferometry/StressLabelledRamsey
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Resolved stress labels recover Ramsey variation exactly up to the shared parity mass. -/

module

public import Mathlib.Algebra.Order.BigOperators.Group.Finset
public import Mathlib.Basic.Real.Basic
import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring

/-! Finite-bin Ramsey statistics of a parity-controlled pointer. -/

@[expose] public section

open scoped BigOperators

namespace StressLabelledRamsey

noncomputable section

/-- The positive and negative Ramsey entries in a bin, interpreted as probabilities for physical visibilities. -/
def plus (weight magnetization visibility : ℝ) : ℝ :=
  (weight + visibility * magnetization) / 2

def minus (weight magnetization visibility : ℝ) : ℝ :=
  (weight - visibility * magnetization) / 2

/-- Contribution of one bin to total variation between two visibility settings. -/
def binVariation (weight magnetization z z' : ℝ) : ℝ :=
  (|plus weight magnetization z - plus weight magnetization z'| +
    |minus weight magnetization z - minus weight magnetization z'|) / 2

private theorem bin_eq (w m z z' : ℝ) :
    binVariation w m z z' = |z - z'| / 2 * |m| := by
  have hp : plus w m z - plus w m z' = (z - z') * m / 2 := by
    unfold plus
    ring
  have hm : minus w m z - minus w m z' = -((z - z') * m / 2) := by
    unfold minus
    ring
  rw [binVariation, hp, hm, abs_neg, abs_div, abs_mul, abs_of_pos (by norm_num : (0 : ℝ) < 2)]
  ring

/-- The instrument compares an unresolved binary record, the binary record with
its stress bin, and the parity-corrected binary record with the same stress bin. -/
theorem stress_labelled_ramsey {J : Type} [Fintype J] (masses : (J → ℝ) × (J → ℝ)) :
    let shared := ∑ j, min (masses.1 j) (masses.2 j)
    (∀ j, 0 ≤ masses.1 j) → (∀ j, 0 ≤ masses.2 j) →
    (∑ j, (masses.1 j + masses.2 j)) = 1 →
    ∀ z z' : ℝ,
      let w := fun j => masses.1 j + masses.2 j
      let q := fun j => masses.1 j - masses.2 j
      let unlabelled := binVariation 1 (∑ j, q j) z z'
      let labelled := ∑ j, binVariation (w j) (q j) z z'
      let corrected := ∑ j, binVariation (w j) (w j) z z'
      (∀ j, plus (w j) (q j) z + minus (w j) (q j) z = w j) ∧
      unlabelled = |z - z'| / 2 * |∑ j, q j| ∧
      unlabelled ≤ labelled ∧
      labelled = |z - z'| / 2 * (1 - 2 * shared) ∧
      corrected = |z - z'| / 2 ∧
      labelled ≤ corrected ∧
      (labelled = corrected ↔ z = z' ∨ ∀ j, masses.1 j = 0 ∨ masses.2 j = 0) := by
  dsimp only
  intro ha hb hnorm z z'
  let a := masses.1
  let b := masses.2
  let q := fun j => a j - b j
  let w := fun j => a j + b j
  let d := |z - z'| / 2
  let s := ∑ j, min (a j) (b j)
  have hw (j : J) : 0 ≤ w j := add_nonneg (ha j) (hb j)
  have hs (j : J) : 0 ≤ min (a j) (b j) := le_min (ha j) (hb j)
  have hS : 0 ≤ s := Finset.sum_nonneg (fun j _ => hs j)
  have hd : 0 ≤ d := div_nonneg (abs_nonneg _) (by norm_num)
  have hdiff (j : J) : |q j| = w j - 2 * min (a j) (b j) := by
    change |a j - b j| = a j + b j - 2 * min (a j) (b j)
    rcases le_total (a j) (b j) with h | h
    · rw [min_eq_left h, abs_of_nonpos (sub_nonpos.mpr h)]
      ring
    · rw [min_eq_right h, abs_of_nonneg (sub_nonneg.mpr h)]
      ring
  have hsum : (∑ j, |q j|) = 1 - 2 * s := by
    simp only [hdiff, Finset.sum_sub_distrib, ← Finset.mul_sum]
    change (∑ j, (masses.1 j + masses.2 j)) - 2 * s = 1 - 2 * s
    rw [hnorm]
  have hjoint : (∑ j, binVariation (w j) (q j) z z') = d * (1 - 2 * s) := by
    simp only [bin_eq, ← Finset.mul_sum, hsum, d]
  have hcorr : (∑ j, binVariation (w j) (w j) z z') = d := by
    simp only [bin_eq, abs_of_nonneg (hw _), ← Finset.mul_sum]
    change d * (∑ j, (masses.1 j + masses.2 j)) = d
    rw [hnorm, mul_one]
  have hbare : binVariation 1 (∑ j, q j) z z' = d * |∑ j, q j| := bin_eq 1 _ _ _
  have hless : d * |∑ j, q j| ≤ d * (1 - 2 * s) := by
    rw [← hsum]
    exact mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs _ _) hd
  have hpure : s = 0 ↔ ∀ j, a j = 0 ∨ b j = 0 := by
    rw [show s = ∑ j, min (a j) (b j) from rfl,
      Finset.sum_eq_zero_iff_of_nonneg (fun j _ => hs j)]
    simp only [Finset.mem_univ, true_implies]
    constructor
    · intro h j
      rcases le_total (a j) (b j) with hle | hle
      · exact Or.inl ((min_eq_left hle).symm.trans (h j))
      · exact Or.inr ((min_eq_right hle).symm.trans (h j))
    · intro h j
      rcases h j with h0 | h0
      · rw [h0, min_eq_left (hb j)]
      · rw [h0, min_eq_right (ha j)]
  refine ⟨fun j => by unfold plus minus; ring, hbare, ?_, hjoint, hcorr, ?_, ?_⟩
  · rw [hbare, hjoint]
    exact hless
  · rw [hjoint, hcorr]
    have h := mul_le_mul_of_nonneg_left (show 1 - 2 * s ≤ 1 by linarith) hd
    simpa only [mul_one] using h
  · rw [hjoint, hcorr]
    constructor
    · intro h
      by_cases he : z = z'
      · exact Or.inl he
      · right
        have hpos : 0 < d := div_pos (abs_pos.mpr (sub_ne_zero.mpr he)) (by norm_num)
        have hh : 1 - 2 * s = 1 := mul_left_cancel₀ hpos.ne' (h.trans (mul_one d).symm)
        exact hpure.mp (by linarith)
    · rintro (he | he)
      · simp [d, he]
      · simp [hpure.mpr he]

end

end StressLabelledRamsey
