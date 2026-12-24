/- GID: D5/S3/Combinatorics/Graph/BalancedDoubleStars/FiveLeaf/Case245/Batch1
   generality: G
   mirror-B: none(waiver:covered-by-five-leaf-proof)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: [mathlib/module/Mathlib.Tactic.Sat.FromLRAT]
   utility: none
   digest: Check a batch of derived clauses in the LRAT refutation. -/

import D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeaf.Case245.Formula

set_option maxRecDepth 100000
set_option maxHeartbeats 0
set_option Elab.async false

namespace D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeaf

five_leaf_batch case245 [] 0 7274
  13670287567281574079
  (include_str "../../../../../../../Evidence/D5/S3/Combinatorics/Graph/BalancedDoubleStars/FiveLeaf/Case245/Formula.result.json")
  trace 6703851086838487419
  (include_str "../../../../../../../Evidence/D5/S3/Combinatorics/Graph/BalancedDoubleStars/FiveLeaf/Case245/Trace.result.json")

/-- Exclusion of the normalized degree partition (2, 4, 5). -/
theorem no245 (χ : Coloring 5) (h : RootData χ 2 4 5)
    (hroot : RootRow χ 2 4) (hswap : SwapOrder χ) : False :=
  case245 (case245.assignment χ) (case245.covered χ h.1 h.2.2.2.2 hroot hswap)

#print axioms no245

end D5.S3.Combinatorics.Graph.BalancedDoubleStars.FiveLeaf
