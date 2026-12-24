/- GID: D5/S3/Combinatorics/Graph/BalancedDoubleStars/FiveLeaf/Case227/Batch1
   generality: G
   mirror-B: none(waiver:covered-by-five-leaf-proof)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Tactic.Sat.FromLRAT]
   utility: none
   digest: Check a batch of derived clauses in the LRAT refutation. -/

import D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeaf.Case227.Formula

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeaf

five_leaf_batch case227 [] 0 18644
  13950150009286664953
  (include_str "../../../../../../../Evidence/D5/S3/Combinatorics/Graph/BalancedDoubleStars/FiveLeaf/Case227/Formula.result.json")
  trace 17434147091593382470
  (include_str "../../../../../../../Evidence/D5/S3/Combinatorics/Graph/BalancedDoubleStars/FiveLeaf/Case227/Trace.result.json")

/-- Exclusion of the normalized degree partition (2, 2, 7). -/
theorem no227 (χ : Coloring 5) (h : RootData χ 2 2 7)
    (hroot : RootRow χ 2 2) (hswap : SwapOrder χ) : False :=
  case227 (case227.assignment χ) (case227.covered χ h.1 h.2.2.2.2 hroot hswap)

#print axioms no227

end D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeaf
