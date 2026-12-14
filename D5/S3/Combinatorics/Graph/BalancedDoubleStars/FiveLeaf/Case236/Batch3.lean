/- GID: D5/S3/Combinatorics/Graph/BalancedDoubleStars/FiveLeaf/Case236/Batch3
   generality: G
   mirror-B: none(waiver:covered-by-five-leaf-proof)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Tactic.Sat.FromLRAT]
   utility: none
   digest: Check a batch of derived clauses in the LRAT refutation. -/

import D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeaf.Case236.Batch2

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeaf

five_leaf_batch case236 [] 40000 40841
  10816241716256697701
  (include_str "../../../../../../../Evidence/D5/S3/Combinatorics/Graph/BalancedDoubleStars/FiveLeaf/Case236/Formula.result.json")
  trace 16475844328140216438
  (include_str "../../../../../../../Evidence/D5/S3/Combinatorics/Graph/BalancedDoubleStars/FiveLeaf/Case236/Trace.result.json")

/-- Exclusion of the normalized degree partition (2, 3, 6). -/
theorem no236 (χ : Coloring 5) (h : RootData χ 2 3 6)
    (hroot : RootRow χ 2 3) (hswap : SwapOrder χ) : False :=
  case236 (case236.assignment χ) (case236.covered χ h.1 h.2.2.2.2 hroot hswap)

#print axioms no236

end D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeaf
