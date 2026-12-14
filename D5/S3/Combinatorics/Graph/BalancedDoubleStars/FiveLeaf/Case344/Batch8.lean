/- GID: D5/S3/Combinatorics/Graph/BalancedDoubleStars/FiveLeaf/Case344/Batch8
   generality: G
   mirror-B: none(waiver:covered-by-five-leaf-proof)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Tactic.Sat.FromLRAT]
   utility: none
   digest: Check a batch of derived clauses in the LRAT refutation. -/

import D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeaf.Case344.Batch7

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeaf

five_leaf_batch case344 [] 140000 145881
  10513680618779649386
  (include_str "../../../../../../../Evidence/D5/S3/Combinatorics/Graph/BalancedDoubleStars/FiveLeaf/Case344/Formula.result.json")
  trace 13379824893933267617
  (include_str "../../../../../../../Evidence/D5/S3/Combinatorics/Graph/BalancedDoubleStars/FiveLeaf/Case344/Trace.result.json")

/-- Exclusion of the normalized degree partition (3, 4, 4). -/
theorem no344 (χ : Coloring 5) (h : RootData χ 3 4 4)
    (hroot : RootRow χ 3 4) (hswap : SwapOrder χ) : False :=
  case344 (case344.assignment χ) (case344.covered χ h.1 h.2.2.2.2 hroot hswap)

#print axioms no344

end D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeaf
