/- GID: D5/S3/Topology/Measures/MarchwickiOddCentre
   generality: I
   mirror-B: D5/B/S3/Topology/Measures/MarchwickiOddCentre
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Topology/Measures/MarchwickiOddCentre.claim; result=D5/S3/Topology/Measures/MarchwickiOddCentre.result; claim=D5/S3/Topology/Measures/MarchwickiOddCentre.claim
   digest: Odd Minkowski powers can have central interior while the next power has gaps at its centre. -/

import Mathlib.Analysis.SpecificLimits.Normed
import Mathlib.Analysis.Normed.Group.FunctionSeries
import Mathlib.Topology.Baire.CompleteMetrizable
import Mathlib.Topology.Baire.Lemmas
import Mathlib.Data.Set.BoolIndicator
import Mathlib.Tactic

/-!
# Marchwicki's Question 4.8

Section 1 of Marchwicki's arXiv:2612.25562v1 identifies central Cantor sets
with normalized fast-convergent achievement sets. This module treats the
implication in the first clause of Question 4.8.
-/

set_option autoImplicit false
set_option relaxedAutoImplicit false

open Set Filter
open scoped Pointwise Topology

namespace D5.S3.Topology.Measures.MarchwickiOddCentre

noncomputable section

private def tail (a : ℕ → ℝ) (n : ℕ) : ℝ := ∑' j : ℕ, a (n + 1 + j)

private def achievement (a : ℕ → ℝ) : Set ℝ :=
  {y | ∃ A : Set ℕ, HasSum (fun i : A => a i.val) y}

private def minkowski (m : ℕ) (C : Set ℝ) : Set ℝ :=
  {y | ∃ f : Fin m → ℝ, (∀ i, f i ∈ C) ∧ ∑ i, f i = y}

/-- The first implication of Question 4.8, using the normalized series
characterization of central Cantor sets. -/
def claim : Prop :=
  ∀ p : ℕ, 5 ≤ p → Odd p →
    ∀ a : ℕ → ℝ, (∀ n, 0 < a n) → Summable a → (∑' n, a n) = 1 →
      (∀ n, tail a n < a n) →
      let C := achievement a
      (p : ℝ) / 2 ∈ interior (minkowski p C) →
        ((p : ℝ) + 1) / 2 ∈ interior (minkowski (p + 1) C)

end
end D5.S3.Topology.Measures.MarchwickiOddCentre
