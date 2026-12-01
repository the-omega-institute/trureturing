/- GID: D5/S1/Words/Expansions/BasePhiNegativeBridge
   generality: I
   mirror-B: none(waiver:formal-unit-only)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Data.Nat.Fib.Zeckendorf]
   digest: Public coordinate and contraction-window tools for two-sided base-phi expansions. -/

import D5.S1.Deficit.DeficitThreeValued
import D5.S1.Deficit.DoubleFaceLength

namespace D5.S1.Words.Expansions.BasePhiNegativeBridge

open D5.S0.Carrier
open D5.S0.Conventions
open D5.S1.Deficit
open D5.S1.Digit
open D5.S1.Scale
open Real

/-- Every canonical Zeckendorf model-set value lies in the closed contraction window. -/
theorem betaContraction_mem_window (v : ℕ) :
    -(goldenConj ^ 2) ≤ betaContraction v ∧ betaContraction v ≤ -goldenConj := by
  rw [betaContraction_eq_sum v]
  exact ⟨window_le_sum _, sum_le_window _⟩

end D5.S1.Words.Expansions.BasePhiNegativeBridge
