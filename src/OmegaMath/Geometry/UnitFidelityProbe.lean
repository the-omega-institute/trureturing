module

import OmegaBuild.Commands
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Ring.Abs
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.Ring

/-!
Omega original.

Three-point Gram tests at unit mutual reading and sharp gap bounds under a weight cutoff.
-/

compile_only_with_mathlib

public section

namespace Omega.Geometry.UnitFidelityProbe

open scoped BigOperators

/-- The three-point Gram form with weights `(1, -1, s)`. -/
def probeGram {R X : Type*} [Ring R] (k : X → X → R) (x y z : X) (s : R) : R :=
  let points := ![x, y, z]
  let weights := ![(1 : R), -1, s]
  ∑ i : Fin 3, ∑ j : Fin 3, weights i * weights j * k (points i) (points j)

private theorem probeGram_eq {R X : Type*} [CommRing R] {k : X → X → R}
    (hsymm : ∀ x y, k x y = k y x) (hdiag : ∀ x, k x x = 1)
    (x y z : X) (s : R) :
    probeGram k x y z s = 2 * (1 - k x y) + 2 * s * (k x z - k y z) + s ^ 2 := by
  simp only [probeGram, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    hdiag, hsymm y x, hsymm z x, hsymm z y]
  ring

variable {R : Type*} [CommRing R] [LinearOrder R] [IsStrictOrderedRing R]

/-- At unit mutual reading, swapping `x` and `y` changes the sign of the reading gap.
For a nonzero weight `r`, both orders pass exactly when twice the absolute gap is at most
`|r|`. Both probes vanish at weight zero. -/
theorem unit_fidelity_probe_nonneg_iff {X : Type*} {k : X → X → R}
    {x y z : X} {r : R}
    (hsymm : ∀ a b, k a b = k b a) (hdiag : ∀ a, k a a = 1)
    (hunit : k x y = 1) :
    (0 ≤ probeGram k x y z r ∧ 0 ≤ probeGram k y x z r) ↔
      r = 0 ∨ 2 * |k x z - k y z| ≤ |r| := by
  have hxy : probeGram k x y z r = r * (r + 2 * (k x z - k y z)) := by
    rw [probeGram_eq hsymm hdiag, hunit]
    ring
  have hyx : probeGram k y x z r = r * (r - 2 * (k x z - k y z)) := by
    rw [probeGram_eq hsymm hdiag, hsymm y x, hunit]
    ring
  have habs : |2 * (k x z - k y z)| = 2 * |k x z - k y z| := by
    rw [abs_mul, abs_two]
  rw [hxy, hyx, ← habs]
  rcases lt_trichotomy r 0 with hr | rfl | hr
  · simp only [hr.ne, false_or, abs_of_neg hr, mul_nonneg_iff, not_le.mpr hr,
      false_and, hr.le, true_and]
    rw [← le_neg_iff_add_nonpos_left, sub_nonpos, abs_le, neg_neg, and_comm]
  · simp
  · rw [or_iff_right hr.ne', abs_of_pos hr, mul_nonneg_iff_of_pos_left hr,
      mul_nonneg_iff_of_pos_left hr, abs_le, neg_le_iff_add_nonneg', sub_nonneg]

/-- At unit mutual reading, a symmetric three-point kernel with diagonal `1` and readings
in `[0, 1]` attains absolute gap `d` and passes every ordered probe at every weight `s ≥ r`
exactly when `0 ≤ d`, `d ≤ 1`, and `2 * d ≤ max r 0`.

A nonpositive cutoff admits the test at `s = d` for any positive gap, which would force
`2 * d ≤ d`. For zero gap the constant-one kernel gives `s ^ 2` at every weight.
The bounds are inclusive. In particular, the gap `1` is attained exactly when `2 ≤ r`. -/
theorem exists_probe_gap_iff (r d : R) :
    (∃ k : Fin 3 → Fin 3 → R,
      (∀ x y, 0 ≤ k x y ∧ k x y ≤ 1) ∧
      (∀ x y, k x y = k y x) ∧
      (∀ x, k x x = 1) ∧
      (∀ x y z s, r ≤ s → 0 ≤ probeGram k x y z s) ∧
      k 0 1 = 1 ∧ |k 0 2 - k 1 2| = d) ↔
    0 ≤ d ∧ d ≤ 1 ∧ 2 * d ≤ max r 0 := by
  constructor
  · rintro ⟨k, range, symm, diag, probe, unit, gap⟩
    have hd : 0 ≤ d := gap ▸ abs_nonneg _
    refine ⟨hd, ?_, ?_⟩
    · rw [← gap, abs_le]
      exact ⟨by linarith only [(range 0 2).1, (range 1 2).2],
        by linarith only [(range 0 2).2, (range 1 2).1]⟩
    · have bound (s : R) (hs : 0 < s) (hrs : r ≤ s) : 2 * d ≤ s := by
        rw [← gap]
        simpa only [hs.ne', false_or, abs_of_pos hs] using
          (unit_fidelity_probe_nonneg_iff symm diag unit).mp
            ⟨probe 0 1 2 s hrs, probe 1 0 2 s hrs⟩
      by_cases hr : 0 < r
      · rw [max_eq_left hr.le]
        exact bound r hr le_rfl
      · have hr0 := le_of_not_gt hr
        rw [max_eq_right hr0]
        by_contra! h
        have hdpos : 0 < d := by linarith only [h]
        have hdd := bound d hdpos (hr0.trans hd)
        linarith only [hdd, hdpos]
  · rintro ⟨hd, hd1, hdr⟩
    let k (i j : Fin 3) : R :=
      if (i = 1 ∧ j = 2) ∨ (i = 2 ∧ j = 1) then 1 - d else 1
    have values (i j : Fin 3) : k i j = 1 - d ∨ k i j = 1 := by
      unfold k
      split_ifs <;> simp
    have range (i j : Fin 3) : 0 ≤ k i j ∧ k i j ≤ 1 := by
      rcases values i j with h | h <;> rw [h] <;> constructor <;> linarith
    have symm (i j : Fin 3) : k i j = k j i := by
      simp only [k, and_comm, or_comm]
    have diag (i : Fin 3) : k i i = 1 := by
      have h : ¬ (i = 1 ∧ i = 2) := by
        rintro ⟨h1, h2⟩
        exact (by decide : (1 : Fin 3) ≠ 2) (h1.symm.trans h2)
      have h' : ¬ (i = 2 ∧ i = 1) := fun ⟨h2, h1⟩ => h ⟨h1, h2⟩
      simp [k, h, h']
    refine ⟨k, range, symm, diag, ?_, by simp [k], ?_⟩
    · intro x y z s hrs
      by_cases hd0 : d = 0
      · rw [probeGram_eq symm diag]
        simpa [k, hd0] using sq_nonneg s
      · have hdpos := lt_of_le_of_ne hd (Ne.symm hd0)
        have hmax : 0 < max r 0 := (mul_pos zero_lt_two hdpos).trans_le hdr
        have hr : 0 < r := (lt_max_iff.mp hmax).resolve_right (lt_irrefl 0)
        rw [max_eq_left hr.le] at hdr
        have diff : -d ≤ k x z - k y z := by
          rcases values x z with hx | hx <;> rcases values y z with hy | hy <;>
            rw [hx, hy] <;> linarith only [hd]
        have hs : 0 ≤ s := hr.le.trans hrs
        have readingSlack := mul_nonneg hs (sub_nonneg.mpr diff)
        have weightSlack := mul_nonneg hs (sub_nonneg.mpr (hdr.trans hrs))
        rw [probeGram_eq symm diag]
        nlinarith only [readingSlack, weightSlack, (range x y).2]
    · simp [k, abs_of_nonneg hd]

end Omega.Geometry.UnitFidelityProbe
