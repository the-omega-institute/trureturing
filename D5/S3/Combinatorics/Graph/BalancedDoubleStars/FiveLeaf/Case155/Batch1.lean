/- GID: D5/S3/Combinatorics/Graph/BalancedDoubleStars/FiveLeaf/Case155/Batch1
   generality: G
   mirror-B: none(waiver:covered-by-five-leaf-proof)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Tactic.Sat.FromLRAT]
   utility: none
   digest: Check a batch of derived clauses in the LRAT refutation. -/

import D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeaf.Case155.Formula

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeaf

five_leaf_batch case155 [] 0 18575
  5186692297590705659
  (include_str "../../../../../../../Evidence/D5/S3/Combinatorics/Graph/BalancedDoubleStars/FiveLeaf/Case155/Formula.result.json")
  trace 14846260028036240407
  (include_str "../../../../../../../Evidence/D5/S3/Combinatorics/Graph/BalancedDoubleStars/FiveLeaf/Case155/Trace.result.json")

/-- Exclusion of the normalized degree partition (1, 5, 5). -/
theorem no155 (χ : Coloring 5) (h : RootData χ 1 5 5)
    (hroot : RootRow χ 1 5) (hswap : SwapOrder χ) : False :=
  case155 (case155.assignment χ) (case155.covered χ h.1 h.2.2.2.2 hroot hswap)

#print axioms no155

end D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeaf
