/- GID: D5/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Potential
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/EdgeColouring/IntervalColoring/Potential
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: [mathlib/module/Mathlib.Data.Fintype.Fin]
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Optimum15.noColoring24; premises=D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder15/Potential15.comparison_diff,D5/S3/Combinatorics/Graph/EdgeColouring/IntervalOrder19/Potential19.comparison_diff
   digest: The discrete minimum principle bounds the endpoint values of a comparison table. -/

/-
admission_basis: escape-witness
Direct frozen dependencies: none.
proof_shape and live content
comparison_endpoint_bound uses the capacity inequality, a least-minimizer argument and the exact endpoint count.
The mathematical source is Lin, arXiv:2612.05310v1, §§1–3. The Lean proof is repository-derived.
-/

import Mathlib.Data.Fintype.Fin
import Mathlib.Data.Finset.Max
import Mathlib.Algebra.BigOperators.Group.Finset.Basic
import Mathlib.Algebra.Order.Ring.Int
import Mathlib.Tactic.Ring

/-! A discrete potential comparison for interval-coloring cut profiles. -/

set_option autoImplicit false

namespace IntervalColoring

variable {span : ℕ}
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

private def potential (coord : Fin span → ℕ) (x : ℕ) : ℤ :=
  (x : ℤ) * ((x : ℤ) - 1) - ∑ t, ramp ((x : ℤ) - coord t)

private def normalized (n : ℕ) (k : ℤ) (coord : Fin span → ℕ) (x : ℕ) : ℤ :=
  k * ((x : ℤ) * potential coord n - (n : ℤ) * potential coord x)

private lemma potential_diff (coord : Fin span → ℕ) (x b : ℕ) (hb : b ≤ x) :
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

private lemma normalized_diff (n : ℕ) (k : ℤ) (coord : Fin span → ℕ) (x b : ℕ) (hb : b ≤ x) :
    2 * normalized n k coord x - normalized n k coord (x - b) - normalized n k coord (x + b) =
      k * (n : ℤ) * (2 * (b : ℤ) ^ 2 - ∑ t, weight x b (coord t)) := by
  rw [← potential_diff coord x b hb]
  unfold normalized
  rw [Nat.cast_sub hb, Nat.cast_add]
  ring

/-- A discrete minimum principle with a possibly different positive step at each point. -/
private lemma comparison_principle (n : ℕ) (f g : ℕ → ℤ) (h0 : g 0 ≤ f 0) (hn : g n ≤ f n)
    (hdiff : ∀ x : ℕ, 0 < x → x < n →
      ∃ b : ℕ, 0 < b ∧ b ≤ x ∧ x + b ≤ n ∧
        2 * (f x - g x) ≥ (f (x - b) - g (x - b)) + (f (x + b) - g (x + b))) :
    ∀ x : ℕ, x ≤ n → g x ≤ f x := by
  let gap (x : ℕ) := f x - g x
  obtain ⟨x, hx, hmin⟩ := Finset.exists_min_image (range (n + 1)) gap (by simp)
  have nonnegative (i : ℕ) (hi : i < (n + 1))
      (hmin_i : ∀ j : ℕ, j < (n + 1) → gap i ≤ gap j) : 0 ≤ gap i := by
    induction i using Nat.strong_induction_on with
    | h i ih =>
      by_contra! hnegative
      have hl : 0 < i := by
        by_contra! h
        have : i = 0 := by omega
        subst i
        exact (not_lt_of_ge (sub_nonneg.mpr h0)) hnegative
      have hr : i < n := by
        by_contra! h
        have : i = n := by omega
        subst i
        exact (not_lt_of_ge (sub_nonneg.mpr hn)) hnegative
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

/-- Each color has an interior coordinate, and every interior cut either contains
no color coordinate or admits a positive step with the internal-edge capacity. -/
def IsCutProfile (n : ℕ) (coord : Fin span → ℕ) : Prop :=
  (∀ t, 1 ≤ coord t ∧ coord t < n) ∧
    ∀ x : ℕ, 0 < x → x < n →
      (∀ t, coord t ≠ x) ∨
        ∃ b : ℕ, 0 < b ∧ b ≤ x ∧ x + b ≤ n ∧
          (∑ t, weight x b (coord t)) ≤ (b : ℤ) * (2 * (b : ℤ) - 1)

/-- A comparison function with bounded second differences is bounded at the two
interior endpoints by the normalized cut potential. -/
theorem comparison_endpoint_bound {n : ℕ} {k : ℤ} {V : ℕ → ℤ} {coord : Fin span → ℕ}
    (hn : 2 ≤ n) (hk : 0 ≤ k) (profile : IsCutProfile n coord)
    (h0 : V 0 ≤ 0) (hnV : V n ≤ 0)
    (hdiff : ∀ x b : ℕ, x ≤ n → b ≤ x → x + b ≤ n →
      2 * V x - V (x - b) - V (x + b) ≤ k * (n : ℤ) * (b : ℤ)) :
    V 1 + V (n - 1) ≤ k * (n : ℤ) * (2 * (n : ℤ) - 2 - (span : ℤ)) := by
  obtain ⟨hcoord, hcut⟩ := profile
  let C := potential coord
  let U := normalized n k coord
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
  have hn_cast : ((n - 1 : ℕ) : ℤ) = (n : ℤ) - 1 := Nat.cast_sub (by omega)
  have hend : C n - C (n - 1) = 2 * (n : ℤ) - 2 - (span : ℤ) := by
    have hs : (∑ t, (ramp ((n : ℤ) - coord t) -
        ramp (((n - 1 : ℕ) : ℤ) - coord t))) = (span : ℤ) := by
      calc
        _ = ∑ _ : Fin span, (1 : ℤ) := by
          apply Finset.sum_congr rfl
          intro t _
          have ht := (hcoord t).2
          unfold ramp
          omega
        _ = _ := by simp
    rw [Finset.sum_sub_distrib] at hs
    calc
      C n - C (n - 1) = 2 * (n : ℤ) - 2 -
          ((∑ t, ramp ((n : ℤ) - coord t)) -
            ∑ t, ramp (((n - 1 : ℕ) : ℤ) - coord t)) := by
        dsimp [C, potential]
        rw [hn_cast]
        ring
      _ = _ := by rw [hs]
  have hl : V 0 ≤ U 0 := by
    change V 0 ≤ k * ((0 : ℤ) * C n - (n : ℤ) * C 0)
    simpa [hC0] using h0
  have hr : V n ≤ U n := by
    change V n ≤ k * ((n : ℤ) * C n - (n : ℤ) * C n)
    simpa using hnV
  have lower := comparison_principle n U V hl hr (by
    intro x hx hx'
    have step (b : ℕ) (hb : 0 < b) (hbl : b ≤ x) (hbr : x + b ≤ n)
        (hs : (∑ t, weight x b (coord t)) ≤ 2 * (b : ℤ) ^ 2 - (b : ℤ)) :
        ∃ b : ℕ, 0 < b ∧ b ≤ x ∧ x + b ≤ n ∧
          2 * (U x - V x) ≥ (U (x - b) - V (x - b)) + (U (x + b) - V (x + b)) := by
      refine ⟨b, hb, hbl, hbr, ?_⟩
      have hcap : (b : ℤ) ≤ 2 * (b : ℤ) ^ 2 - ∑ t, weight x b (coord t) := by omega
      have hU : k * (n : ℤ) * (b : ℤ) ≤ 2 * U x - U (x - b) - U (x + b) := by
        change _ ≤ 2 * normalized n k coord x - normalized n k coord (x - b) -
          normalized n k coord (x + b)
        rw [normalized_diff n k coord x b hbl]
        exact Int.mul_le_mul_of_nonneg_left hcap (mul_nonneg hk (Int.natCast_nonneg n))
      have hV := hdiff x b (by omega) hbl hbr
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
  calc
    _ ≤ U 1 + U (n - 1) := add_le_add (lower 1 (by omega)) (lower (n - 1) (by omega))
    _ = k * (n : ℤ) * (C n - C (n - 1)) := by
      change k * ((1 : ℤ) * C n - (n : ℤ) * C 1) +
        k * (((n - 1 : ℕ) : ℤ) * C n - (n : ℤ) * C (n - 1)) = _
      rw [hC1, hn_cast]
      ring
    _ = _ := by rw [hend]

end IntervalColoring
