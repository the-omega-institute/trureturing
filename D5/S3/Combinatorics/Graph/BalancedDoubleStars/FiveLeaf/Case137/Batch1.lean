/- GID: D5/S3/Combinatorics/Graph/BalancedDoubleStars/FiveLeaf/Case137/Batch1
   generality: G
   mirror-B: none(waiver:covered-by-five-leaf-proof)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Tactic.Sat.FromLRAT]
   utility: none
   digest: Check a batch of derived clauses in the LRAT refutation. -/

import D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeaf.Case137.Formula

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeaf

five_leaf_batch case137 [] 0 6516
  3238848913483798067
  (include_str "../../../../../../../Evidence/D5/S3/Combinatorics/Graph/BalancedDoubleStars/FiveLeaf/Case137/Formula.result.json")
  trace 16888066312010905012
  (include_str "../../../../../../../Evidence/D5/S3/Combinatorics/Graph/BalancedDoubleStars/FiveLeaf/Case137/Trace.result.json")

/-- Exclusion of the normalized degree partition (1, 3, 7). -/
theorem no137 (χ : Coloring 5) (h : RootData χ 1 3 7)
    (hroot : RootRow χ 1 3) (hswap : SwapOrder χ) : False :=
  case137 (case137.assignment χ) (case137.covered χ h.1 h.2.2.2.2 hroot hswap)

#print axioms no137

end D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeaf
