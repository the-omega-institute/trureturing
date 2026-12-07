/- GID: D5/S3/Analytic/PetojevicTamura/Comparison
   generality: G
   mirror-B: D5/B/S3/Analytic/PetojevicTamura/Comparison
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Exact finite-defect supremum limit from the Selberg estimate. -/

import D5.S3.Analytic.PetojevicTamura.Sieve.DyadicProgressionBound
import Mathlib.Topology.Order.Basic

namespace PetojevicTamura

open Filter
open scoped symmDiff Topology

/-- Absolute discrepancy between the prime fraction and the fraction among integers. -/
noncomputable def discrepancy (G : Set ℕ+) (x : ℝ) : ℝ :=
  |(primeCount G x : ℝ) / (Nat.primeCounting ⌊x⌋₊ : ℝ) - (count G x : ℝ) / x|

/-- The literal supremum limit in Problem 14.4. -/
theorem problem144Supremum
    (h : ∀ K : ℕ, ∀ ε : ℝ, 0 < ε → ∃ X : ℝ, 2 ≤ X ∧
      ∀ x : ℝ, X ≤ x → ∀ G : Set ℕ+,
        (∃ hf : (G ∆ (T ⁻¹' G)).Finite, hf.toFinset.sup (fun n => (n : ℕ)) ≤ K) →
          discrepancy G x < ε) (K : ℕ) :
    Tendsto (fun x : ℝ =>
      sSup {d : ℝ | ∃ G : Set ℕ+,
        (∃ h : (G ∆ (T ⁻¹' G)).Finite, h.toFinset.sup (fun n => (n : ℕ)) ≤ K) ∧
        d = discrepancy G x}) atTop (𝓝 0) := by
  have emptyEligible : ∃ hf : ((∅ : Set ℕ+) ∆ (T ⁻¹' ∅)).Finite,
      hf.toFinset.sup (fun n => (n : ℕ)) ≤ K :=
    (finite_cutoff_iff_tail ∅ K).2 (fun _ _ => Iff.rfl)
  apply tendsto_order.2
  constructor
  · intro a ha
    obtain ⟨X, _, hX⟩ := h K 1 zero_lt_one
    filter_upwards [eventually_ge_atTop X] with x hx
    have upper : ∀ b ∈ {d : ℝ | ∃ G : Set ℕ+,
        (∃ hf : (G ∆ (T ⁻¹' G)).Finite, hf.toFinset.sup (fun n => (n : ℕ)) ≤ K) ∧
        d = discrepancy G x}, b ≤ 1 := by
      rintro b ⟨G, hG, rfl⟩
      exact (hX x hx G hG).le
    have nonnegative : 0 ≤ discrepancy ∅ x := by
      unfold discrepancy
      exact abs_nonneg _
    exact ha.trans_le (nonnegative.trans (le_csSup ⟨1, upper⟩ ⟨∅, emptyEligible, rfl⟩))
  · intro b hb
    obtain ⟨X, _, hX⟩ := h K (b / 2) (half_pos hb)
    filter_upwards [eventually_ge_atTop X] with x hx
    apply lt_of_le_of_lt _ (half_lt_self hb)
    refine csSup_le ?_ ?_
    · exact ⟨discrepancy ∅ x, ∅, emptyEligible, rfl⟩
    rintro _ ⟨G, hG, rfl⟩
    exact (hX x hx G hG).le

/-- The supremum in Problem 14.4 converges given the discrete Selberg mean-square bound. -/
theorem problem144SupremumOfSelberg (hSelberg : SelbergSumBound) (K : ℕ) :
    Tendsto (fun x : ℝ =>
      sSup {d : ℝ | ∃ G : Set ℕ+,
        (∃ h : (G ∆ (T ⁻¹' G)).Finite, h.toFinset.sup (fun n => (n : ℕ)) ≤ K) ∧
        d = discrepancy G x}) atTop (𝓝 0) :=
  problem144Supremum (uniformComparison_of_selberg hSelberg) K

end PetojevicTamura
