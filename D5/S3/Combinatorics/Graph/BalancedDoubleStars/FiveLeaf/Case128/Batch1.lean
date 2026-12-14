/- GID: D5/S3/Combinatorics/Graph/BalancedDoubleStars/FiveLeaf/Case128/Batch1
   generality: G
   mirror-B: none(waiver:covered-by-five-leaf-proof)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Tactic.Sat.FromLRAT]
   utility: none
   digest: Check a batch of derived clauses in the LRAT refutation. -/

import D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeaf.Case128.Formula

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeaf

five_leaf_batch case128 [] 0 2200
  1476357524814377467
  (include_str "../../../../../../../Evidence/D5/S3/Combinatorics/Graph/BalancedDoubleStars/FiveLeaf/Case128/Formula.result.json")
  trace 16962465248398342967
  (include_str "../../../../../../../Evidence/D5/S3/Combinatorics/Graph/BalancedDoubleStars/FiveLeaf/Case128/Trace.result.json")

/-- Exclusion of the normalized degree partition (1, 2, 8). -/
theorem no128 (χ : Coloring 5) (h : RootData χ 1 2 8)
    (hroot : RootRow χ 1 2) (hswap : SwapOrder χ) : False :=
  case128 (case128.assignment χ) (case128.covered χ h.1 h.2.2.2.2 hroot hswap)

#print axioms no128

end D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeaf
