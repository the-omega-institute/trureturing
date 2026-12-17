/- GID: D5/S3/Combinatorics/Graph/Kneser/FaultVisibilityPostSubcubic
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/Kneser/FaultVisibilityPostSubcubic
   mirror-E: none(waiver:pure-mathematics-no-experimental-evidence-claim)
   anchors: []
   utility: none
   digest: Exact outer Kneser visibility on the post-subcubic fault interval. -/

import D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityVariableDegree

/-! Omega original.

The post-subcubic interval of Cicerone's Problem 1 (arXiv:2612.20000v1)
has three exact outer visibility values. The first branch includes its
second fault value precisely at odd orders.
-/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.Kneser.FaultVisibility.VariableDegree

open private outerShortest_card_le_variableDegree_aux
  from D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityVariableDegree.UpperBound

open private outerShortest_attains_variableDegree
  from D5.S3.Combinatorics.Graph.Kneser.FaultVisibilityVariableDegree

/-- Exact outer visibility for the post-subcubic interval of Problem 1. -/
theorem outerShortest_postSubcubic_exact {n k : ℕ} (hn : 61 ≤ n)
    (hlo : 3 * n / 2 < k + 10) (hhi : k + 13 ≤ 2 * n) :
    let j := k + 10 - 3 * n / 2
    IsGreatest {s : ℕ | ∃ X : Finset (Edge n), X.card = s ∧ OuterShortest X k}
      (n.choose 2 -
        (if j = 1 ∨ (j = 2 ∧ n % 2 = 1) then k + 11
         else if j ≤ 3 then k + 12 else k + 13)) := by
  let j := k + 10 - 3 * n / 2
  change IsGreatest {s : ℕ | ∃ X : Finset (Edge n), X.card = s ∧ OuterShortest X k}
    (n.choose 2 -
      (if j = 1 ∨ (j = 2 ∧ n % 2 = 1) then k + 11
       else if j ≤ 3 then k + 12 else k + 13))
  have horder : 6 * 3 + 24 < n := by omega
  have hlower : 3 * n / 2 - 3 * 3 ≤ k := by omega
  have hupper : k < (3 + 1) * n / 2 - 3 * (3 + 1) := by omega
  have hfirst : (k + 11 ≤ (3 * n + 5) / 2) ↔ j = 1 ∨ (j = 2 ∧ n % 2 = 1) := by
    dsimp [j]
    omega
  have hsecond : (k + 12 ≤ (3 * n + 10) / 2) ↔ j ≤ 3 := by
    dsimp [j]
    omega
  have hexact : IsGreatest {s : ℕ | ∃ X : Finset (Edge n), X.card = s ∧ OuterShortest X k}
      (n.choose 2 -
        (if k + 11 ≤ (3 * n + 5) / 2 then k + 11
         else if k + 12 ≤ (3 * n + 10) / 2 then k + 12 else k + 13)) :=
    ⟨outerShortest_attains_variableDegree (d := 3) horder hupper, by
      rintro _ ⟨X, rfl, hX⟩
      exact outerShortest_card_le_variableDegree_aux (d := 3) (by decide) horder hlower hupper hX⟩
  simpa only [hfirst, hsecond] using hexact

end D5.S3.Combinatorics.Graph.Kneser.FaultVisibility.VariableDegree
