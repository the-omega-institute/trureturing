import D5.S3.Arith.Robin.EulerLayerInventoryGrowth
import D5.S3.Arith.Robin.PriceRecord.ActualBalancedExtremizer
import Mathlib.NumberTheory.Bertrand
import Mathlib.NumberTheory.Chebyshev

/- Statements for Lean 4.35.0, supplied with paper proofs in proof.txt. -/

noncomputable section

namespace D5.S3.Arith.Robin.ExchangeDepthTarget

open scoped BigOperators
open D5.S3.Arith.GoldenResourceOptimalInteger (goldenResourceObjective)
open D5.S3.Arith.Robin.ActualTwoPriceDefect (clock price)
open D5.S3.Weil.GronwallLowerEnvelope (robinLogMargin)

def primeMoveDistance (m n : ℕ) : ℕ :=
  ∑ p ∈ m.primeFactors ∪ n.primeFactors,
    (m.factorization p - n.factorization p) + (n.factorization p - m.factorization p)

def OwnPriceStrict (n : ℕ) : Prop :=
  ∀ m : ℕ, 0 < m → m ≠ n →
    goldenResourceObjective (price (Real.log (n : ℝ))) m <
      goldenResourceObjective (price (Real.log (n : ℝ))) n

def NonincreasingPrimeExponents (n : ℕ) : Prop :=
  ∀ p r : ℕ, p.Prime → r.Prime → p < r → n.factorization r ≤ n.factorization p

def moveClockBound (d : ℕ) (t : ℝ) : ℝ :=
  (d : ℝ) * Real.log ((2 : ℝ) ^ (d + 1) * t)

/-- Finite interval theorem using the actual least colossally abundant optimizer at each price. -/
def FiniteExchangeWindow : Prop :=
  ∀ (d : ℕ) (a b : ℝ), 1 ≤ d → 2 * (d : ℝ) ≤ a →
    Real.log (5040 : ℝ) < a → a < b →
    a + 2 * moveClockBound d a < clock a →
    clock b + moveClockBound d b < b →
    ∃ N : ℕ, 5040 < N ∧ clock a ≤ Real.log (N : ℝ) ∧
      Real.log (N : ℝ) ≤ clock b ∧ OwnPriceStrict N ∧
      NonincreasingPrimeExponents N ∧
      (∀ n : ℕ, 0 < n → a ≤ Real.log (n : ℝ) → Real.log (n : ℝ) ≤ b →
        robinLogMargin N ≤ robinLogMargin n) ∧
      (∀ n : ℕ, 5040 < n → primeMoveDistance N n ≤ d →
        robinLogMargin N ≤ robinLogMargin n)

/-- The square-root-scale consequence of Littlewood's classical ψ oscillation. -/
def LittlewoodInput : Prop :=
  ∀ K T : ℝ, 0 < K → 2 ≤ T →
    (∃ a : ℝ, T ≤ a ∧ K * Real.sqrt a < Chebyshev.psi a - a) ∧
    (∃ b : ℝ, T ≤ b ∧ K * Real.sqrt b < b - Chebyshev.psi b)

/-- The strict threshold dichotomy from Robin's theorem and its strict counterexample implication. -/
def RobinHeightDichotomy : Prop :=
  (∀ n : ℕ, 5040 < n → 0 < robinLogMargin n) ∨
    (∃ n : ℕ, 5040 < n ∧ robinLogMargin n < 0)

/-- Both the starting number and a strict improvement have unique support at their own prices. -/
def UnboundedExchangeDepth : Prop :=
  ∀ d L : ℕ, ∃ N M : ℕ, 5040 < N ∧ L < N ∧ 5040 < M ∧
    OwnPriceStrict N ∧ OwnPriceStrict M ∧
    NonincreasingPrimeExponents N ∧ NonincreasingPrimeExponents M ∧
    (N ∣ M ∨ M ∣ N) ∧ d < primeMoveDistance N M ∧
    robinLogMargin M < robinLogMargin N ∧
    ∀ n : ℕ, 5040 < n → primeMoveDistance N n ≤ d →
      robinLogMargin N ≤ robinLogMargin n

/-
Proof targets with the published analytic suppliers explicit:

theorem finite_exchange_window : FiniteExchangeWindow
theorem unbounded_exchange_depth_of_littlewood
    (hL : LittlewoodInput) (hR : RobinHeightDichotomy) : UnboundedExchangeDepth

Supplying LittlewoodInput and RobinHeightDichotomy gives the unconditional
mathematical statement. The finite theorem needs neither analytic supplier.
-/

end D5.S3.Arith.Robin.ExchangeDepthTarget
