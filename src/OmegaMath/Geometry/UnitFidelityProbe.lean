module

import OmegaBuild.Commands
public import Mathlib.Algebra.BigOperators.Fin
public import Mathlib.Algebra.Order.Field.Rat
public import Mathlib.Algebra.Order.Ring.Abs
meta import Mathlib.Tactic.Linarith
meta import Mathlib.Tactic.Ring

/-!
Omega original.

Three-point Gram tests at a prescribed weight.
-/

compile_only_with_mathlib

public section

namespace Omega.Geometry.UnitFidelityProbe

open scoped BigOperators

/-- The three-point Gram form with weights `(1, -1, s)`. -/
def probeGram {X : Type*} (k : X → X → ℚ) (x y z : X) (s : ℚ) : ℚ :=
  let points := ![x, y, z]
  let weights := ![(1 : ℚ), -1, s]
  ∑ i : Fin 3, ∑ j : Fin 3, weights i * weights j * k (points i) (points j)

private theorem probeGram_eq {X : Type*} {k : X → X → ℚ}
    (hsymm : ∀ x y, k x y = k y x) (hdiag : ∀ x, k x x = 1)
    (x y z : X) (s : ℚ) :
    probeGram k x y z s = 2 * (1 - k x y) + 2 * s * (k x z - k y z) + s ^ 2 := by
  simp only [probeGram, Fin.sum_univ_three, Matrix.cons_val_zero, Matrix.cons_val_one,
    Matrix.cons_val_two, Matrix.head_cons, Matrix.tail_cons,
    hdiag, hsymm y x, hsymm z x, hsymm z y]
  ring

/-- At unit mutual reading, the two orders of one positive-weight probe bound
the absolute difference of the two readings. -/
theorem unit_fidelity_probe_gap_le {X : Type*} {k : X → X → ℚ}
    {x y z : X} {r : ℚ} (hr : 0 < r)
    (hsymm : ∀ a b, k a b = k b a) (hdiag : ∀ a, k a a = 1)
    (hunit : k x y = 1) (hxy : 0 ≤ probeGram k x y z r)
    (hyx : 0 ≤ probeGram k y x z r) :
    2 * |k x z - k y z| ≤ r := by
  rw [probeGram_eq hsymm hdiag, hunit] at hxy
  rw [probeGram_eq hsymm hdiag, hsymm y x, hunit] at hyx
  have lower : 0 ≤ r * (r + 2 * (k x z - k y z)) := by nlinarith only [hxy]
  have upper : 0 ≤ r * (r - 2 * (k x z - k y z)) := by nlinarith only [hyx]
  rw [← abs_of_pos (show (0 : ℚ) < 2 by decide), ← abs_mul]
  exact abs_le.mpr ⟨by linarith only [nonneg_of_mul_nonneg_right lower hr],
    by linarith only [nonneg_of_mul_nonneg_right upper hr]⟩

/-- A positive lower cutoff on the probe weight allows exactly the absolute
reading gaps `0 ≤ d`, `d ≤ 1`, and `2 * d ≤ r` at unit fidelity. The witnesses
on three points pass every ordered probe at every weight at least `r`. -/
theorem exists_probe_gap_iff (r d : ℚ) (hr : 0 < r) :
    (∃ k : Fin 3 → Fin 3 → ℚ,
      (∀ x y, 0 ≤ k x y ∧ k x y ≤ 1) ∧
      (∀ x y, k x y = k y x) ∧
      (∀ x, k x x = 1) ∧
      (∀ x y z s, r ≤ s → 0 ≤ probeGram k x y z s) ∧
      k 0 1 = 1 ∧ |k 0 2 - k 1 2| = d) ↔
    0 ≤ d ∧ d ≤ 1 ∧ 2 * d ≤ r := by
  constructor
  · rintro ⟨k, range, symm, diag, probe, unit, rfl⟩
    refine ⟨abs_nonneg _, abs_le.mpr ⟨?_, ?_⟩, ?_⟩
    · linarith only [(range 0 2).1, (range 1 2).2]
    · linarith only [(range 0 2).2, (range 1 2).1]
    · exact unit_fidelity_probe_gap_le hr symm diag unit
        (probe 0 1 2 r le_rfl) (probe 1 0 2 r le_rfl)
  · rintro ⟨hd, hd1, hdr⟩
    let k (i j : Fin 3) : ℚ :=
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
