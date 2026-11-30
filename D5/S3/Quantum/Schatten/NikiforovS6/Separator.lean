/- GID: D5/S3/Quantum/Schatten/NikiforovS6/Separator
   generality: G
   mirror-B: D5/B/S3/Quantum/Schatten/NikiforovS6/Separator
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Integer quadratic tests exclude capped distributions on two balanced classes. -/

import Mathlib.Analysis.Matrix.PosDef
import Mathlib.Algebra.Order.Star.Real

/-! Separation by integer tests of two rational positive semidefinite constraints. -/

namespace D5.S3.Quantum.Schatten.NikiforovS6.Separator

open Matrix
open scoped BigOperators

/-- A signed quadratic test with a nonnegative integral multiplier. -/
structure Test (d : Type*) where
  vector : d → ℤ
  negative : Bool
  multiplier : ℕ

def Test.sign {d : Type*} (t : Test d) : ℤ := if t.negative then -1 else 1

def coefficient {d : Type*} [Fintype d] (v : d → ℤ) (tests : List (Test d)) : ℤ :=
  (tests.map fun t => (t.multiplier : ℤ) * (t.vector ⬝ᵥ v)^2).sum

def lowerBound {d : Type*} [Fintype d] (B : Matrix d d ℤ) (tests : List (Test d)) : ℤ :=
  (tests.map fun t => -t.sign * t.multiplier * 408 * (t.vector ⬝ᵥ (B *ᵥ t.vector))).sum

/-- A threshold bounds the sum of the three largest coefficients from above. -/
def classBound {ι : Type*} (s : Finset ι) (a : ι → ℤ) (threshold : ℤ) : ℤ :=
  3 * threshold + ∑ i ∈ s, max 0 (a i - threshold)

def rejects {d ι : Type*} [Fintype d] (B : Matrix d d ℤ) (v : ι → d → ℤ)
    (positive negative : Finset ι) (tests : List (Test d)) (p q : ℤ) : Bool :=
  decide (1000 * (classBound positive (fun i => coefficient (v i) tests) p +
      classBound negative (fun i => coefficient (v i) tests) q) < 6 * lowerBound B tests)

private theorem capped_sum_le {ι : Type*} (s : Finset ι) (a : ι → ℤ) (t : ℤ)
    (w : ι → ℝ) (hw : ∀ i ∈ s, 0 ≤ w i ∧ w i ≤ 1 / 6)
    (hm : ∑ i ∈ s, w i = 1 / 2) :
    6 * ∑ i ∈ s, (a i : ℝ) * w i ≤ (classBound s a t : ℝ) := by
  have hpoint i (hi : i ∈ s) :
      6 * ((a i : ℝ) - t) * w i ≤ max 0 ((a i : ℝ) - t) := by
    rcases le_total 0 ((a i : ℝ) - t) with h | h
    · rw [max_eq_right h]
      nlinarith [mul_nonneg h (sub_nonneg.2 (hw i hi).2)]
    · rw [max_eq_left h]
      exact mul_nonpos_of_nonpos_of_nonneg
        (mul_nonpos_of_nonneg_of_nonpos (by norm_num) h) (hw i hi).1
  have hsum := Finset.sum_le_sum hpoint
  simp only [mul_sub, sub_mul, Finset.sum_sub_distrib, mul_assoc, ← Finset.mul_sum] at hsum
  rw [hm] at hsum
  unfold classBound
  push_cast
  linarith

/-- A class with fewer than three types cannot carry half the mass. -/
theorem three_le_card_of_capped_mass {ι : Type*} (s : Finset ι) (w : ι → ℝ)
    (hw : ∀ i ∈ s, w i ≤ 1 / 6) (hm : ∑ i ∈ s, w i = 1 / 2) : 3 ≤ s.card := by
  have h := Finset.sum_le_sum (g := fun _ => (1 / 6 : ℝ)) hw
  rw [hm] at h
  simp only [Finset.sum_const, nsmul_eq_mul] at h
  have hc : (3 : ℝ) ≤ s.card := by linarith
  exact_mod_cast hc

private theorem combined_test {d ι : Type*} [Fintype d] (B : Matrix d d ℤ)
    (v : ι → d → ℤ) (positive negative : Finset ι) (w : ι → ℝ)
    (tests : List (Test d))
    (h : ∀ x : d → ℤ, ∀ σ : Bool,
      -(if σ then (-1 : ℝ) else 1) * 408 * (↑(x ⬝ᵥ (B *ᵥ x)) : ℝ) ≤
       1000 * ((∑ i ∈ positive, (↑(x ⬝ᵥ v i) : ℝ)^2 * w i) +
          ∑ i ∈ negative, (↑(x ⬝ᵥ v i) : ℝ)^2 * w i)) :
    (lowerBound B tests : ℝ) ≤ 1000 *
      ((∑ i ∈ positive, (coefficient (v i) tests : ℝ) * w i) +
        ∑ i ∈ negative, (coefficient (v i) tests : ℝ) * w i) := by
  induction tests with
  | nil => simp [lowerBound, coefficient]
  | cons t tests ih =>
    have ht := mul_le_mul_of_nonneg_left (h t.vector t.negative)
      (show 0 ≤ (t.multiplier : ℝ) by positivity)
    have hsign : (t.sign : ℝ) = if t.negative then -1 else 1 := by
      unfold Test.sign
      split <;> norm_num
    simp only [lowerBound, coefficient, List.map_cons, List.sum_cons]
    simp only [Int.cast_add, Int.cast_mul, Int.cast_neg, Int.cast_natCast, Int.cast_ofNat,
      Int.cast_pow]
    change _ + (lowerBound B tests : ℝ) ≤ 1000 *
      ((∑ i ∈ positive, ((t.multiplier : ℝ) * (↑(t.vector ⬝ᵥ v i) : ℝ)^2 +
        (coefficient (v i) tests : ℝ)) * w i) +
      ∑ i ∈ negative, ((t.multiplier : ℝ) * (↑(t.vector ⬝ᵥ v i) : ℝ)^2 +
        (coefficient (v i) tests : ℝ)) * w i)
    simp only [hsign, add_mul, Finset.sum_add_distrib, mul_assoc, ← Finset.mul_sum]
    nlinarith only [ih, ht]

/-- A successful integer check contradicts the two quadratic constraints and the
two capped half-mass constraints. -/
theorem rejects_sound {d ι : Type*} [Fintype d] (B : Matrix d d ℤ)
    (v : ι → d → ℤ) (positive negative : Finset ι) (tests : List (Test d)) (p q : ℤ)
    (hr : rejects B v positive negative tests p q = true) (w : ι → ℝ)
    (hw : ∀ i, 0 ≤ w i ∧ w i ≤ 1 / 6)
    (hp : ∑ i ∈ positive, w i = 1 / 2) (hn : ∑ i ∈ negative, w i = 1 / 2)
    (h : ∀ x : d → ℤ, ∀ σ : Bool,
      -(if σ then (-1 : ℝ) else 1) * 408 * (↑(x ⬝ᵥ (B *ᵥ x)) : ℝ) ≤
       1000 * ((∑ i ∈ positive, (↑(x ⬝ᵥ v i) : ℝ)^2 * w i) +
          ∑ i ∈ negative, (↑(x ⬝ᵥ v i) : ℝ)^2 * w i)) :
    False := by
  have hc := combined_test B v positive negative w tests h
  have h1 := capped_sum_le positive (fun i => coefficient (v i) tests) p w
    (fun i _ => hw i) hp
  have h2 := capped_sum_le negative (fun i => coefficient (v i) tests) q w
    (fun i _ => hw i) hn
  have hd := of_decide_eq_true hr
  have hd' : (1000 : ℝ) *
      ((classBound positive (fun i => coefficient (v i) tests) p : ℝ) +
       (classBound negative (fun i => coefficient (v i) tests) q : ℝ)) <
        6 * (lowerBound B tests : ℝ) := by exact_mod_cast hd
  linarith

end D5.S3.Quantum.Schatten.NikiforovS6.Separator
