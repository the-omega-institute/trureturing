/- GID: D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Potential15
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Potential15
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Data.Fintype.Fin]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Events15.noColoring24; premises=D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Potential15.comparison_diff
   digest: Triangular constraints on order-15 event profiles exclude 24 colors. -/

/-
admission_basis: escape-witness
Direct frozen dependencies: none.
proof_shape and live content
comparison_diff: content. Kernel decision checks the table on every admissible cut step.
noProfile24: content. The checked comparison and minimum principle force
incompatible endpoint bounds.
-/

import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Tactic.Ring

/-! A finite Takagi comparison excludes triangular profiles of width 24. -/

set_option autoImplicit false

namespace IntervalOrder15
open Finset
open scoped BigOperators

/-- The triangular weight of a color at coordinate y at the cut (x,b). -/
def weight (x b y : ℕ) : ℤ :=
  max ((b : ℤ) - max ((x : ℤ) - y) ((y : ℤ) - x)) 0

private def ramp (x : ℤ) : ℤ := max x 0

private lemma weight_eq (x b y : ℕ) (hb : b ≤ x) :
    weight x b y = ramp ((x - b : ℕ) - (y : ℤ)) +
      ramp ((x + b : ℕ) - (y : ℤ)) - 2 * ramp ((x : ℤ) - y) := by
  unfold weight ramp
  rw [Nat.cast_sub hb, Nat.cast_add]
  omega

private def potential (coord : Fin 24 → ℕ) (x : ℕ) : ℤ :=
  (x : ℤ) * ((x : ℤ) - 1) - ∑ t, ramp ((x : ℤ) - coord t)

private def normalized (coord : Fin 24 → ℕ) (x : ℕ) : ℤ :=
  (x : ℤ) * potential coord 15 - 15 * potential coord x

private lemma potential_diff (coord : Fin 24 → ℕ) (x b : ℕ) (hb : b ≤ x) :
    potential coord (x - b) + potential coord (x + b) - 2 * potential coord x =
      2 * (b : ℤ) ^ 2 - ∑ t, weight x b (coord t) := by
  have hsum : (∑ t, weight x b (coord t)) =
      (∑ t, ramp ((x - b : ℕ) - (coord t : ℤ))) +
      (∑ t, ramp ((x + b : ℕ) - (coord t : ℤ))) -
      2 * ∑ t, ramp ((x : ℤ) - coord t) := by
    simp_rw [weight_eq x b _ hb, two_mul, Finset.sum_sub_distrib, Finset.sum_add_distrib]
  rw [hsum]
  unfold potential
  rw [Nat.cast_sub hb, Nat.cast_add]
  ring

private lemma normalized_diff (coord : Fin 24 → ℕ) (x b : ℕ) (hb : b ≤ x) :
    2 * normalized coord x - normalized coord (x - b) - normalized coord (x + b) =
      15 * (2 * (b : ℤ) ^ 2 - ∑ t, weight x b (coord t)) := by
  rw [← potential_diff coord x b hb]
  unfold normalized
  rw [Nat.cast_sub hb, Nat.cast_add]
  ring

/-- 15 times Lin's order-15 comparison function, tabulated on 0 through 15.
Its finite second-difference inequalities suffice for the bound. -/
def comparison (x : ℕ) : ℤ :=
  ([0, 31, 47, 60, 64, 75, 75, 68, 68, 75, 75, 64, 60, 47, 31, 0] : List ℤ)[x]?.getD 0

theorem comparison_diff (x b : ℕ) (hx : x ≤ 15) (hb : b ≤ x) (hr : x + b ≤ 15) :
    2 * comparison x - comparison (x - b) - comparison (x + b) ≤ 15 * (b : ℤ) := by
  have checked : ∀ x : Fin 16, ∀ b : Fin 8,
      b.val ≤ x.val → x.val + b.val ≤ 15 →
      2 * comparison x.val - comparison (x.val - b.val) - comparison (x.val + b.val) ≤
        15 * (b.val : ℤ) := by decide
  exact checked ⟨x, by omega⟩ ⟨b, by omega⟩ hb hr

/-- A discrete minimum principle with a possibly different positive step at each point. -/
private lemma comparison_principle (f g : ℕ → ℤ) (h0 : g 0 ≤ f 0) (h15 : g 15 ≤ f 15)
    (hdiff : ∀ x : ℕ, 0 < x → x < 15 →
      ∃ b : ℕ, 0 < b ∧ b ≤ x ∧ x + b ≤ 15 ∧
        2 * (f x - g x) ≥ (f (x - b) - g (x - b)) + (f (x + b) - g (x + b))) :
    ∀ x : ℕ, x ≤ 15 → g x ≤ f x := by
  let gap (x : ℕ) := f x - g x
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image (range 16) gap (by simp)
  have nonnegative (i : ℕ) (hi : i < 16)
      (hmin_i : ∀ j : ℕ, j < 16 → gap i ≤ gap j) : 0 ≤ gap i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_contra! hnegative
      have hl : 0 < i := by
        by_contra! h
        have : i = 0 := by omega
        subst i
        exact (not_lt_of_ge (sub_nonneg.mpr h0)) hnegative
      have hr : i < 15 := by
        by_contra! h
        have : i = 15 := by omega
        subst i
        exact (not_lt_of_ge (sub_nonneg.mpr h15)) hnegative
      obtain ⟨b, hb, hbl, hbr, hd⟩ := hdiff i hl hr
      change gap (i - b) + gap (i + b) ≤ 2 * gap i at hd
      have hleft := hmin_i (i - b) (by omega)
      have hright := hmin_i (i + b) (by omega)
      have heq : gap (i - b) = gap i := by omega
      have hprev := ih (i - b) (by omega) (by omega) (fun j hj => heq ▸ hmin_i j hj)
      omega
  intro j hj
  have hx0 := nonnegative x (mem_range.mp hx) fun i hi => hmin i (mem_range.mpr hi)
  exact sub_nonneg.mp (hx0.trans (hmin j (mem_range.mpr (by omega))))

/-- The order-15 triangular inequalities already exclude 24 colors.
Zero-width cuts contribute no colors at the cut. -/
theorem noProfile24 (coord : Fin 24 → ℕ)
    (hcoord : ∀ t, 1 ≤ coord t ∧ coord t ≤ 14)
    (hcut : ∀ x : ℕ, 0 < x → x < 15 →
      (∀ t, coord t ≠ x) ∨
        ∃ b : ℕ, 0 < b ∧ b ≤ x ∧ x + b ≤ 15 ∧
          (∑ t, weight x b (coord t)) ≤ (b : ℤ) * (2 * (b : ℤ) - 1)) : False := by
  let C := potential coord
  let U := normalized coord
  have hC (x : ℕ) (hx : x ≤ 1) : C x = (x : ℤ) * ((x : ℤ) - 1) := by
    change _ - (∑ t, ramp ((x : ℤ) - coord t)) = _
    have hsum : (∑ t, ramp ((x : ℤ) - coord t)) = 0 := by
      apply Finset.sum_eq_zero
      intro t _
      have ht := (hcoord t).1
      unfold ramp
      omega
    rw [hsum, sub_zero]
  have hC0 : C 0 = 0 := by simpa using hC 0 (by decide)
  have hC1 : C 1 = 0 := by simpa using hC 1 (by decide)
  have hend : C 15 - C 14 = 4 := by
    change 15 * (15 - 1) - (∑ t, ramp (15 - (coord t : ℤ))) -
      (14 * (14 - 1) - (∑ t, ramp (14 - (coord t : ℤ)))) = 4
    have hs : (∑ t, (ramp (15 - (coord t : ℤ)) - ramp (14 - (coord t : ℤ)))) = 24 := by
      calc
        _ = ∑ _ : Fin 24, (1 : ℤ) := by
          apply Finset.sum_congr rfl
          intro t _
          have ht := (hcoord t).2
          unfold ramp
          omega
        _ = 24 := by simp
    rw [Finset.sum_sub_distrib] at hs
    omega
  have hl : comparison 0 ≤ U 0 := by
    change 0 ≤ 0 * C 15 - 15 * C 0
    rw [hC0]
    omega
  have hr : comparison 15 ≤ U 15 := by
    change 0 ≤ 15 * C 15 - 15 * C 15
    omega
  have lower := comparison_principle U comparison hl hr (by
    intro x hx hx'
    have step (b : ℕ) (hb : 0 < b) (hbl : b ≤ x) (hbr : x + b ≤ 15)
        (hs : (∑ t, weight x b (coord t)) ≤ 2 * (b : ℤ) ^ 2 - (b : ℤ)) :
        ∃ b : ℕ, 0 < b ∧ b ≤ x ∧ x + b ≤ 15 ∧
          2 * (U x - comparison x) ≥
            (U (x - b) - comparison (x - b)) + (U (x + b) - comparison (x + b)) := by
      refine ⟨b, hb, hbl, hbr, ?_⟩
      have hU : 2 * U x - U (x - b) - U (x + b) ≥ 15 * (b : ℤ) := by
        change 2 * normalized coord x - normalized coord (x - b) -
          normalized coord (x + b) ≥ 15 * (b : ℤ)
        rw [normalized_diff coord x b hbl]
        omega
      have hV := comparison_diff x b (by omega) hbl hbr
      omega
    rcases hcut x hx hx' with hzero | ⟨b, hb, hbl, hbr, hs⟩
    · apply step 1 (by decide) (by omega) (by omega)
      have hz : (∑ t, weight x 1 (coord t)) = 0 := by
        apply Finset.sum_eq_zero
        intro t _
        have ht := hzero t
        unfold weight
        omega
      rw [hz]
      decide
    · apply step b hb hbl hbr
      convert hs using 1
      ring)
  have hfirst : 31 ≤ U 1 := lower 1 (by decide)
  have hlast : 31 ≤ U 14 := lower 14 (by decide)
  change 31 ≤ 1 * C 15 - 15 * C 1 at hfirst
  change 31 ≤ 14 * C 15 - 15 * C 14 at hlast
  rw [hC1] at hfirst
  omega

end IntervalOrder15
