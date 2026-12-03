/- GID: D5/S3/Combinatorics/GilLopezWeiner/PermutationCounts
   generality: I
   mirror-B: none(waiver:covered-by-gil-lopez-weiner-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: The positional counting series and their binomial inversion. -/

import D5.S3.Combinatorics.GilLopezWeiner.WeightedBinomial
import D5.S3.Combinatorics.GilLopezWeiner.MarkedSuffix
import Mathlib.Data.List.Permutation
import Mathlib.Data.Finset.Powerset
import Mathlib.RingTheory.PowerSeries.Basic

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Finset

namespace GilLopezWeiner

open PowerSeries

/-- One-line permutations of the alphabet 1 through n, each occurring once. -/
def permutationWords (n : ℕ) : Finset (List ℕ) :=
  (List.range' 1 n).permutations.toFinset

@[simp] theorem mem_permutationWords (n : ℕ) (w : List ℕ) :
    w ∈ permutationWords n ↔ w.Perm (List.range' 1 n) := by
  simp [permutationWords, List.mem_permutations]

/-- The indices in one-line notation realize the two differences in §1. -/
def separated (a k n : ℕ) (w : List ℕ) : Prop :=
  1 ≤ a ∧ a < n ∧ w.idxOf n = w.idxOf a + k ∧
    ∀ b, 1 ≤ b → b < a → w.idxOf n < w.idxOf b

noncomputable def avoidingWords (n : ℕ) : Finset (List ℕ) := by
  classical
  exact (permutationWords n).filter (fun w => ¬ MarkedSuffix.Has1324 w)

noncomputable def separatedWords (a k n : ℕ) : Finset (List ℕ) := by
  classical
  exact (avoidingWords n).filter (separated a k n)

/-- The paper sets T_{a,0} to |S_{a-1}(1324)| times X^a. -/
noncomputable def TCount (a k n : ℕ) : ℕ :=
  if k = 0 then
    if n = a then (avoidingWords (a - 1)).card else 0
  else (separatedWords a k n).card

noncomputable def T (a k : ℕ) : PowerSeries ℤ :=
  PowerSeries.mk (fun n => (TCount a k n : ℤ))

/-- A primitive of length n+1 contributes at degree n. -/
noncomputable def f : PowerSeries ℤ :=
  PowerSeries.mk (fun n => (TCount 1 1 (n + 1) : ℤ))

/-- Conjecture 1(i), with the quantifier ranging over all degrees. -/
def ConjectureOne : Prop :=
  ∀ a k, 1 ≤ a → a ≤ k → ∀ n,
    coeff n (∑ j ∈ range (k + 1),
      (-1 : PowerSeries ℤ) ^ j * (k.choose j : PowerSeries ℤ) *
        f ^ j * T a (k - j)) = 0

/-- Weighted binomial inversion reduces the published identity to the
forward count and the bound on the support of the core series. -/
theorem conjectureOne_of_forward_count (H : ℕ → ℕ → PowerSeries ℤ)
    (hcount : ∀ a, 1 ≤ a → ∀ k, T a k = weightedBinomial f (H a) k)
    (hsupport : ∀ a k, 1 ≤ a → a ≤ k → H a k = 0) :
    ConjectureOne := by
  intro a k ha hk n
  have hEq : T a = weightedBinomial f (H a) := funext (hcount a ha)
  have h := weightedBinomial_inverse f (H a) k
  rw [← hEq, hsupport a k ha hk] at h
  unfold weightedBinomial at h
  simp only [neg_eq_neg_one_mul f, mul_pow] at h
  have he :
      (∑ j ∈ range (k + 1), (-1 : PowerSeries ℤ) ^ j * (k.choose j : PowerSeries ℤ) *
        f ^ j * T a (k - j)) = 0 := by
    simpa only [mul_left_comm, mul_assoc] using h
  rw [he, map_zero]


end GilLopezWeiner
