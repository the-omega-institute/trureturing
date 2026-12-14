/- GID: D5/S3/Combinatorics/CrosswordGrid/LewisWonConjecture24
   generality: I
   mirror-B: D5/B/S3/Combinatorics/CrosswordGrid/LewisWonConjecture24
   mirror-E: none(waiver:external-open-problem-resolution)
   anchors: []
   utility: none
   digest: Sparse complete rook counts attain the Lewis–Won scale exactly below square-root sparsity. -/

import Batteries.Tactic.OpenPrivate
import D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.Definitions
import Mathlib.Analysis.Asymptotics.Lemmas
import D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.Endpoint
import D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.SparseAsymptotics

/-! Resolution of Lewis–Won Conjecture 2.4, with uniform finite estimates. -/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open private M_zero from D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.Endpoint
open private sparse_log_ratio_sandwich eventually_rookCount_le_scale_of_sparse
  tendsto_maxRatio_one_iff tendsto_centeredRatio_one_of_littleO_sqrt
  tendsto_ratios_of_quadraticScale tendsto_ratios_natSqrt centered_quarterPower_witness from
  D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24.SparseAsymptotics

namespace D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24

open D5.S3.Combinatorics.CrosswordRookCounts
open Filter Asymptotics
open scoped Nat Topology

/-- The uniform log bounds give the eventual sparse upper bound and characterize
asymptotic equality. The centered diagonal supplies a witness with growing black count. -/
theorem result :
    (∀ n : ℕ, M n 0 = n !) ∧
    (∀ n k : ℕ, 4096 * k ≤ n →
      -4 * quadraticScale n k - 159 * cubicScale n k ≤ Real.log (centeredRatio n k) ∧
        Real.log (centeredRatio n k) ≤ Real.log (maxRatio n k) ∧
        Real.log (maxRatio n k) ≤ -4 * quadraticScale n k + 904 * cubicScale n k) ∧
    (∀ K : ℕ → ℕ, (fun n => (K n : ℝ)) =o[atTop] (fun n => (n : ℝ)) →
      (∀ᶠ n in atTop, ∀ W : Finset (Cell n), blackCount W = K n →
        (rookCount W : ℝ) ≤ centeredScale n (K n)) ∧
      (Tendsto (fun n => maxRatio n (K n)) atTop (𝓝 1) ↔
        (fun n => (K n : ℝ)) =o[atTop] (fun n => Real.sqrt (n : ℝ))) ∧
      ((fun n => (K n : ℝ)) =o[atTop] (fun n => Real.sqrt (n : ℝ)) →
        Tendsto (fun n => centeredRatio n (K n)) atTop (𝓝 1)) ∧
      (∀ q : ℝ, Tendsto (fun n => quadraticScale n (K n)) atTop (𝓝 q) →
        Tendsto (fun n => maxRatio n (K n)) atTop (𝓝 (Real.exp (-4 * q))) ∧
          Tendsto (fun n => centeredRatio n (K n)) atTop (𝓝 (Real.exp (-4 * q))))) ∧
    (Tendsto (fun n => maxRatio n (Nat.sqrt n)) atTop (𝓝 (Real.exp (-4))) ∧
      Tendsto (fun n => centeredRatio n (Nat.sqrt n)) atTop (𝓝 (Real.exp (-4)))) ∧
    (∃ (K : ℕ → ℕ) (G : (n : ℕ) → Finset (Cell n)),
      Tendsto K atTop atTop ∧
      (fun n => (K n : ℝ)) =o[atTop] (fun n => (n : ℝ)) ∧
      (fun n => (K n : ℝ)) =o[atTop] (fun n => Real.sqrt (n : ℝ)) ∧
      (∀ n, blackCount (G n) = K n) ∧
      Tendsto (fun n => (rookCount (G n) : ℝ) / centeredScale n (K n)) atTop (𝓝 1)) := by
  refine ⟨M_zero, fun _ _ h => sparse_log_ratio_sandwich h, ?_, tendsto_ratios_natSqrt, ?_⟩
  · intro K hK
    exact ⟨eventually_rookCount_le_scale_of_sparse hK, tendsto_maxRatio_one_iff hK,
      tendsto_centeredRatio_one_of_littleO_sqrt hK,
      fun _ hq => tendsto_ratios_of_quadraticScale hK hq⟩
  · exact ⟨fun n => n.sqrt.sqrt, fun n => centeredDiagonal n n.sqrt.sqrt,
      centered_quarterPower_witness⟩

end D5.S3.Combinatorics.CrosswordGrid.LewisWonConjecture24
