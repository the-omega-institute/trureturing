/- GID: D5/S3/Analytic/PetojevicTamura/Dynamics/CollatzInvariant
   generality: G
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Collatz Invariant. -/

module

public import Mathlib.Data.PNat.Basic
public import Mathlib.Data.Set.Finite.Basic
public import Mathlib.Data.Set.SymmDiff
public import Mathlib.NumberTheory.PrimeCounting
public import Mathlib.Algebra.Notation.Indicator
public import Mathlib.Algebra.Order.Archimedean.Real.Basic
public import Mathlib.Algebra.Order.BigOperators.Group.Finset
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.Ring
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Push

@[expose] public section

/-!
# Finite-defect invariance and indicator transfer for the shortcut Collatz map

Petojević–Tamura, arXiv:2611.39424v1, (1.1), Definition 5.1,
§11.1, (12.19), and Problem 14.4.
-/

namespace PetojevicTamura

open Function Finset
open scoped symmDiff

/-- The shortcut Collatz map on positive natural numbers. -/
def T (a : ℕ+) : ℕ+ :=
  ⟨if (a : ℕ) % 2 = 0 then (a : ℕ) / 2 else (3 * (a : ℕ) + 1) / 2, by
    have ha := a.pos
    split <;> omega⟩

/-- The exceptional inputs at which membership changes under one step. -/
def defect (G : Set ℕ+) : Set ℕ+ := G ∆ (T ⁻¹' G)

/-- Definition 5.1. -/
def FiniteDefect (G : Set ℕ+) : Prop := (defect G).Finite

/-- Maximum exceptional input, with the empty maximum equal to zero. -/
noncomputable def cutoff (G : Set ℕ+) (h : FiniteDefect G) : ℕ :=
  h.toFinset.sup (fun a => (a : ℕ))

/-- Invariance on every positive input strictly above the fixed threshold. -/
def TailInvariant (G : Set ℕ+) (K : ℕ) : Prop :=
  ∀ a : ℕ+, K < (a : ℕ) → (a ∈ G ↔ T a ∈ G)

private theorem mem_defect_iff (G : Set ℕ+) (a : ℕ+) :
    a ∈ defect G ↔ ¬ (a ∈ G ↔ T a ∈ G) := by
  classical
  simp only [defect, Set.mem_symmDiff, Set.mem_preimage]
  tauto

private theorem cutoff_le_iff (G : Set ℕ+) (h : FiniteDefect G) (K : ℕ) :
    cutoff G h ≤ K ↔ TailInvariant G K := by
  classical
  rw [cutoff, Finset.sup_le_iff]
  constructor
  · intro hb a ha
    by_contra hn
    exact (not_le_of_gt ha) (hb a (h.mem_toFinset.mpr ((mem_defect_iff G a).mpr hn)))
  · intro ht a ha
    by_contra hn
    exact (mem_defect_iff G a).mp (h.mem_toFinset.mp ha) (ht a (lt_of_not_ge hn))

theorem finite_cutoff_iff_tail (G : Set ℕ+) (K : ℕ) :
    (∃ h : FiniteDefect G, cutoff G h ≤ K) ↔ TailInvariant G K := by
  constructor
  · rintro ⟨h, hb⟩
    exact (cutoff_le_iff G h K).mp hb
  · intro ht
    have hf : FiniteDefect G := by
      apply Set.Finite.of_finite_image (f := fun a : ℕ+ => (a : ℕ))
        (hi := Subtype.val_injective.injOn)
      refine (Finset.range (K + 1)).finite_toSet.subset ?_
      rintro _ ⟨a, ha, rfl⟩
      change (a : ℕ) ∈ Finset.range (K + 1)
      apply Finset.mem_range.mpr
      by_contra hn
      exact (mem_defect_iff G a).mp ha (ht a (by omega))
    exact ⟨hf, (cutoff_le_iff G hf K).mpr ht⟩

/-- The number of positive members of G at most x. -/
noncomputable def count (G : Set ℕ+) (x : ℝ) : ℕ := by
  classical
  exact ((Finset.Icc 1 ⌊x⌋₊).filter (fun m => m ∈ (fun a : ℕ+ => (a : ℕ)) '' G)).card

/-- The number of primes in G at most x. -/
noncomputable def primeCount (G : Set ℕ+) (x : ℝ) : ℕ := by
  classical
  exact ((Nat.primesLE ⌊x⌋₊).filter (fun m => m ∈ (fun a : ℕ+ => (a : ℕ)) '' G)).card

/-- The epsilon formulation of Problem 14.4, with a single threshold for all eligible G.
The denominator is the real x and the prime counts include primes at most floor(x). -/
def UniformComparison : Prop :=
  ∀ K : ℕ, ∀ ε : ℝ, 0 < ε →
    ∃ X : ℝ, 2 ≤ X ∧ ∀ x : ℝ, X ≤ x →
      ∀ G : Set ℕ+, (∃ h : FiniteDefect G, cutoff G h ≤ K) →
        |(primeCount G x : ℝ) / (Nat.primeCounting ⌊x⌋₊ : ℝ) -
          (count G x : ℝ) / x| < ε

/-- Each step decreases its input by at most a factor of two. -/
private theorem le_two_mul_T (a : ℕ+) : (a : ℕ) ≤ 2 * (T a : ℕ) := by
  have ha := a.pos
  change (a : ℕ) ≤ 2 * (if (a : ℕ) % 2 = 0 then (a : ℕ) / 2 else (3 * (a : ℕ) + 1) / 2)
  split <;> omega

private theorem le_pow_mul_iterate (n : ℕ) (a : ℕ+) :
    (a : ℕ) ≤ 2 ^ n * ((T^[n]) a : ℕ) := by
  induction n generalizing a with
  | zero => simp
  | succ n ih =>
    rw [Function.iterate_succ_apply, pow_succ]
    calc
      (a : ℕ) ≤ 2 * (T a : ℕ) := le_two_mul_T a
      _ ≤ 2 * (2 ^ n * ((T^[n]) (T a) : ℕ)) := Nat.mul_le_mul_left 2 (ih (T a))
      _ = (2 ^ n * 2) * ((T^[n]) (T a) : ℕ) := by ac_rfl

/-- A starting height above 2^n K keeps the membership constant through n steps. -/
theorem mem_iterate_iff_of_large (G : Set ℕ+) {K n : ℕ} (ht : TailInvariant G K)
    (a : ℕ+) (ha : 2 ^ n * K < (a : ℕ)) :
    a ∈ G ↔ (T^[n]) a ∈ G := by
  induction n generalizing a with
  | zero => rfl
  | succ n ih =>
    have hstart : 2 ^ n * K < (a : ℕ) := by
      have hpow : (2 : ℕ) ^ n ≤ 2 ^ (n + 1) := Nat.pow_le_pow_right (by decide) (Nat.le_succ n)
      exact (Nat.mul_le_mul_right K hpow).trans_lt ha
    have hnext : K < ((T^[n]) a : ℕ) := by
      by_contra! h
      exact (not_le_of_gt hstart) ((le_pow_mul_iterate n a).trans (Nat.mul_le_mul_left _ h))
    rw [Function.iterate_succ_apply']
    exact (ih a hstart).trans (ht _ hnext)

/-- Count of odd branches among the first n steps. -/
def oddCount (n : ℕ) (a : ℕ+) : ℕ :=
  ∑ j ∈ Finset.range n, ((T^[j]) a : ℕ) % 2

/-- Equal time and equal accumulated odd-branch count. -/
def Balanced (n : ℕ) (a b : ℕ+) : Prop :=
  (T^[n]) a = (T^[n]) b ∧ oddCount n a = oddCount n b

/-- Positive starting value shifted by a nonnegative integer. -/
def shift (a : ℕ+) (c : ℕ) : ℕ+ := ⟨(a : ℕ) + c, Nat.lt_of_lt_of_le a.pos (Nat.le_add_right _ _)⟩

/-- The real-valued characteristic function of G. -/
noncomputable def indicator (G : Set ℕ+) : ℕ+ → ℝ :=
  G.indicator (fun _ => 1)

/-- The restriction of the failure set U_n(c) to positive starts and nonnegative shifts. -/
def exceptional (n c : ℕ) : Set ℕ+ := {a | ¬ Balanced n a (shift a c)}

theorem indicator_transfer (G : Set ℕ+) {K n c : ℕ} (ht : TailInvariant G K)
    (a : ℕ+) (ha : 2 ^ n * K < (a : ℕ)) :
    |indicator G a - indicator G (shift a c)| ≤ indicator (exceptional n c) a := by
  classical
  by_cases hc : Balanced n a (shift a c)
  · have hb : 2 ^ n * K < (shift a c : ℕ) := by
      change 2 ^ n * K < (a : ℕ) + c
      omega
    have hm := (mem_iterate_iff_of_large G ht a ha).trans
      (hc.1 ▸ (mem_iterate_iff_of_large G ht (shift a c) hb).symm)
    have he : indicator G a = indicator G (shift a c) := by simp [indicator, Set.indicator_apply, hm]
    rw [he, sub_self, abs_zero]
    simp [indicator, exceptional, hc]
  · simp only [indicator, Set.indicator_apply, exceptional, Set.mem_ofPred_eq, hc,
      not_false_eq_true, ite_true]
    split <;> split <;> simp

/-- Equation (12.19), first in unnormalized sum form.
Using shifts 1 through H preserves the range in the source. -/
private theorem indicator_sum_transfer (G : Set ℕ+) {K n : ℕ} (ht : TailInvariant G K)
    (a : ℕ+) (ha : 2 ^ n * K < (a : ℕ)) (H : ℕ) :
    |(H : ℝ) * indicator G a -
      ∑ c ∈ Finset.Icc 1 H, indicator G (shift a c)| ≤
      ∑ c ∈ Finset.Icc 1 H, indicator (exceptional n c) a := by
  have hconst : (H : ℝ) * indicator G a =
      ∑ _c ∈ Finset.Icc 1 H, indicator G a := by simp
  rw [hconst, ← Finset.sum_sub_distrib]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    (Finset.sum_le_sum fun c _ => indicator_transfer G ht a ha)

/-- The normalized indicator estimate (12.19). The right side depends on the map,
the starting input, and the iteration and shift bounds. It is uniform over G. -/
theorem indicator_average_transfer (G : Set ℕ+) {K n : ℕ} (ht : TailInvariant G K)
    (a : ℕ+) (ha : 2 ^ n * K < (a : ℕ)) {H : ℕ} (hH : 0 < H) :
    |indicator G a - (∑ c ∈ Finset.Icc 1 H, indicator G (shift a c)) / (H : ℝ)| ≤
      (∑ c ∈ Finset.Icc 1 H, indicator (exceptional n c) a) / (H : ℝ) := by
  have hpos : (0 : ℝ) < H := Nat.cast_pos.mpr hH
  have h := div_le_div_of_nonneg_right (indicator_sum_transfer G ht a ha H) hpos.le
  have hquotient : |((H : ℝ) * indicator G a -
      ∑ c ∈ Finset.Icc 1 H, indicator G (shift a c)) / (H : ℝ)| ≤
      (∑ c ∈ Finset.Icc 1 H, indicator (exceptional n c) a) / (H : ℝ) := by
    simpa only [abs_div, abs_of_pos hpos] using h
  simpa only [sub_div, mul_div_cancel_left₀ _ hpos.ne'] using hquotient

end PetojevicTamura
