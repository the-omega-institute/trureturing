/- GID: D5/S3/Combinatorics/Graph/BalancedDoubleStars/FiveLeaf/Case146/Batch1
   generality: G
   mirror-B: none(waiver:covered-by-five-leaf-proof)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Tactic.Sat.FromLRAT]
   utility: none
   digest: Check a batch of derived clauses in the LRAT refutation. -/

import D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeaf.Case146.Formula

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeaf

five_leaf_batch case146 [] 0 19194
  17454439000921255451
  (include_str "../../../../../../../Evidence/D5/S3/Combinatorics/Graph/BalancedDoubleStars/FiveLeaf/Case146/Formula.result.json")
  trace 3678948645037852536
  (include_str "../../../../../../../Evidence/D5/S3/Combinatorics/Graph/BalancedDoubleStars/FiveLeaf/Case146/Trace.result.json")

/-- Exclusion of the normalized degree partition (1, 4, 6). -/
theorem no146 (χ : Coloring 5) (h : RootData χ 1 4 6)
    (hroot : RootRow χ 1 4) (hswap : SwapOrder χ) : False :=
  case146 (case146.assignment χ) (case146.covered χ h.1 h.2.2.2.2 hroot hswap)

#print axioms no146

end D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeaf
