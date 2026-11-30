/- GID: D5/S3/Combinatorics/Graph/HypercubeCritical/ComponentBoundary/Placement/FiveCube/SignedBanks/Q9FourteenPurePrismBudget
   generality: G
   mirror-B: none(waiver:covered-by-q9-eight-pure-opposite-edges-blueprint)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Counting cubic spokes in the red prism and blue receivers gives opposite integer bounds. -/

import Mathlib.Tactic

/-! Count chosen and opposite populations on the two centres of the red prism.
Comparing this count with the blue receiver budget refutes the normalized
fourteen-pure layout whose red support is a prism over a three-leaf star. -/

set_option autoImplicit false

namespace D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPurePrismBudget

/-- The prism has two centres and two synchronized three-leaf families.
Every opposite leaf has at most one neighbour in a centre bank. Subtracting the
two centre degree sums cancels all edges internal to the centres. -/
theorem center_leaf_bound {d a b H K U V : ℕ}
    (hchosen : H + 3 * (a + b) = 3 * d)
    (hcapacity : H + K ≤ 34)
    (hspokes : U + V = 3 * d)
    (hdegree : 3 * H + V = 3 * K + U)
    (hleaves : U + K ≤ 3 * d) :
    9 * d ≤ 34 + 12 * (a + b) := by
  omega

/-- The red bound in the extremal order case is sharpened by the direction
whose two far-side banks are full when the red order is 126. -/
theorem red_direction_bound {d n₉ n₁₃ : ℕ}
    (horder : 6 * d ≤ 2 * 12 + 4 * 17 + n₉ + n₁₃)
    (h₉ : n₉ ≤ 17) (h₁₃ : n₁₃ ≤ 17)
    (hparity : d % 2 = (n₉ + n₁₃) % 2) :
    d ≤ 20 := by
  omega

/-- The two blue receiver bounds force opposite integer bounds on the red
direction count after subtracting the chosen count in one leaf family. -/
theorem no_prism_budgets {d a b x : ℕ}
    (hred : d ≤ 20)
    (hspokes : 9 * d ≤ 34 + 12 * (a + b))
    (ha : 2 ≤ a) (ha_max : a ≤ 5)
    (hx : 1 ≤ x) (hx_small : 1 < a → x ≤ 2)
    (ha_small : 1 < x → a ≤ 2)
    (hblue : 258 + 6 * b ≤ 6 * d + 181 + 8 * x)
    (hblue_strong : a = 5 → x = 1 → 258 + 6 * b ≤ 6 * d + 183) :
    False := by
  have hupper : d ≤ b + a + 7 := by omega
  have hmix : 35 ≤ 6 * a + 8 * x := by omega
  have hx₂ := hx_small (by omega)
  have ha₅ : a = 5 := by
    by_cases hx₁ : x = 1
    · omega
    · have := ha_small (by omega)
      omega
  have hx₁ : x = 1 := by
    by_contra hne
    have := ha_small (by omega)
    omega
  have hstrong := hblue_strong ha₅ hx₁
  omega

#print axioms center_leaf_bound
#print axioms red_direction_bound
#print axioms no_prism_budgets

end D5.S3.Combinatorics.Graph.HypercubeCritical.ComponentBoundary.Placement.Q9FourteenPurePrismBudget
