/- GID: D5/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesargues
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/CayleyGraphs/FokamSouopBitjokaDesargues
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Structural exclusion of the Desargues graph at abelian Cayley order 30 and degree six. -/

module

import Mathlib.Algebra.BigOperators.Ring.Finset
import Mathlib.Algebra.Field.ZMod
import Mathlib.Tactic.NormNum.Prime
import Mathlib.Tactic.Ring

/-!
# The tight Desargues candidate in Problem 2

A finite Fourier transform in characteristic 211 constrains the indicator of the
ten omitted vertices. Its support gives a separation along the two coordinates
of the Chinese remainder decomposition of the cyclic host.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaDesargues

open Finset
open scoped BigOperators

private abbrev C := ZMod 30
private abbrev K := ZMod 211

private instance : Fact (Nat.Prime 211) := ⟨by norm_num⟩

private def phase (x : C) : K := 10 ^ x.val

private theorem phase_add (x y : C) : phase (x + y) = phase x * phase y := by
  simp only [phase, ZMod.val_add, ← pow_add]
  have h : (10 : K) ^ 30 = 1 := by decide
  conv_rhs => rw [← Nat.mod_add_div (x.val + y.val) 30, pow_add, pow_mul, h, one_pow, mul_one]

private theorem phase_ne_one : ∀ x : C, x ≠ 0 → phase x ≠ 1 := by decide +kernel

private theorem phase_sum (x : C) :
    (∑ k : C, phase (x * k)) = if x = 0 then 30 else 0 := by
  split_ifs with hx
  · subst x
    simp [phase, ZMod.card]
  · have h := Equiv.sum_comp (Equiv.addRight (1 : C)) (fun k : C => phase (x * k))
    change (∑ k : C, phase (x * (k + 1))) = ∑ k : C, phase (x * k) at h
    simp only [mul_add, mul_one, phase_add, ← Finset.sum_mul] at h
    have h' : (∑ k : C, phase (x * k)) * (phase x - 1) = 0 := by
      rwa [mul_sub, mul_one, sub_eq_zero]
    exact (mul_eq_zero.mp h').resolve_right (sub_ne_zero.mpr (phase_ne_one x hx))

private def fourier (f : C → K) (k : C) : K := ∑ x : C, f x * phase (k * x)

private theorem fourier_shift (f : C → K) (k s : C) :
    (∑ x : C, f (x + s) * phase (k * x)) = fourier f k * phase (-(k * s)) := by
  rw [fourier, Finset.sum_mul]
  rw [← Equiv.sum_comp (Equiv.addRight s) (fun x : C => f x * phase (k * x) * phase (-(k * s)))]
  apply Finset.sum_congr rfl
  intro x _
  change f (x + s) * phase (k * x) = f (x + s) * phase (k * (x + s)) * phase (-(k * s))
  rw [mul_assoc, ← phase_add, mul_add, add_neg_cancel_right]

private theorem fourier_inversion (f : C → K) (x : C) :
    (∑ k : C, fourier f k * phase (-(k * x))) = 30 * f x := by
  simp only [fourier, Finset.sum_mul, mul_assoc, ← phase_add, ← sub_eq_add_neg, ← mul_sub]
  rw [Finset.sum_comm]
  simp only [← Finset.mul_sum, mul_comm _ (_ - x), phase_sum]
  -- The character sum has just one nonzero term.
  simp [mul_comm, sub_eq_zero]

private theorem fourier_annihilated (S : Finset C) (f : C → K)
    (heq : ∀ x, (∑ s ∈ S, f (x + s)) + 3 * f x = 3) {k : C} (hk : k ≠ 0) :
    fourier f k * (3 + ∑ s ∈ S, phase (-(k * s))) = 0 := by
  have h := congrArg (fun g : C → K => ∑ x : C, g x * phase (k * x)) (funext heq)
  change (∑ x : C, ((∑ s ∈ S, f (x + s)) + 3 * f x) * phase (k * x)) =
    (∑ x : C, 3 * phase (k * x)) at h
  simp only [add_mul, Finset.sum_add_distrib, Finset.sum_mul, mul_assoc, ← Finset.mul_sum] at h
  rw [phase_sum, ite_eq_right hk, mul_zero, Finset.sum_comm] at h
  simp only [fourier_shift, ← Finset.mul_sum] at h
  rw [mul_add, mul_comm _ (3 : K), add_comm]
  exact h

private def splitFrequency (k : C) : Prop := k.val % 3 = 0 ∨ k.val % 10 = 0

private instance (k : C) : Decidable (splitFrequency k) := inferInstanceAs
  (Decidable (k.val % 3 = 0 ∨ k.val % 10 = 0))

private theorem split_frequency_coordinates : ∀ k : C, splitFrequency k →
    k * 10 = 0 ∨ k * 21 = 0 := by decide +kernel

private theorem fourier_separates (f : C → K)
    (hsupport : ∀ k, ¬ splitFrequency k → fourier f k = 0) (x : C) :
    f x = f (10 * x) + f (21 * x) - f 0 := by
  apply mul_left_cancel₀ (show (30 : K) ≠ 0 by decide)
  rw [mul_sub, mul_add, ← fourier_inversion f x, ← fourier_inversion f (10 * x),
    ← fourier_inversion f (21 * x), ← fourier_inversion f 0, ← Finset.sum_add_distrib,
    ← Finset.sum_sub_distrib]
  apply Finset.sum_congr rfl
  intro k _
  by_cases hk : splitFrequency k
  · rcases split_frequency_coordinates k hk with h | h
    · have h' : k * 21 = k := by
        calc
          _ = k * 10 + k * 21 := by rw [h, zero_add]
          _ = k := by rw [← mul_add, show (10 + 21 : C) = 1 by decide, mul_one]
      simp [← mul_assoc, h, h']
    · have h' : k * 10 = k := by
        calc
          _ = k * 10 + k * 21 := by rw [h, add_zero]
          _ = k := by rw [← mul_add, show (10 + 21 : C) = 1 by decide, mul_one]
      simp [← mul_assoc, h, h']
  · simp [hsupport k hk]

private def pairedPhase (k s : C) : K := phase (k * s) + phase (-(k * s))

private def representative (s : C) : Prop := 0 < s.val ∧ s.val < 15 ∧ s.val % 3 ≠ 0

private instance (s : C) : Decidable (representative s) := inferInstanceAs
  (Decidable (0 < s.val ∧ s.val < 15 ∧ s.val % 3 ≠ 0))

private def generatingTriple (a b c : C) : Prop :=
  (a.val % 2 ≠ 0 ∨ b.val % 2 ≠ 0 ∨ c.val % 2 ≠ 0) ∧
  (a.val % 5 ≠ 0 ∨ b.val % 5 ≠ 0 ∨ c.val % 5 ≠ 0)

private instance (a b c : C) : Decidable (generatingTriple a b c) := inferInstanceAs
  (Decidable ((_ ∨ _ ∨ _) ∧ (_ ∨ _ ∨ _)))

set_option maxRecDepth 100000 in
set_option maxHeartbeats 2500000 in
-- Kernel reduction checks the finite table of paired character values.
private theorem residue_table : ∀ (k : C), ¬ splitFrequency k →
    ∀ a : C, representative a → ∀ b : C, representative b → ∀ c : C,
    representative c → generatingTriple a b c →
    3 + pairedPhase k a + pairedPhase k b + pairedPhase k c ≠ 0 := by
  decide +kernel

end D5.S3.Combinatorics.Graph.CayleyGraphs.FokamSouopBitjokaDesargues
