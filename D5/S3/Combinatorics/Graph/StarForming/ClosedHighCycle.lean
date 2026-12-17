/- GID: D5/S3/Combinatorics/Graph/StarForming/ClosedHighCycle
   generality: G
   mirror-B: D5/B/S3/Combinatorics/Graph/StarForming/ClosedHighCycle
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Original zero-hub and closed high-cycle two-hub score proofs. -/

import D5.S3.Combinatorics.Graph.StarForming.LongCoreUpper

/-! Cell constraints from formal/StarForming/ClosedHighCycle.lean,
subquorum-colorings 48728b42d39ab3de5de251c61da5a404ec418a69,
Apache-2.0. The hypotheses must be extracted from the actual graph;
no numerical parameter wrapper replaces that extraction. -/


namespace D5.S3.Combinatorics.Graph.StarForming.ClosedHighCycle

open D5.S3.Combinatorics.Graph.StarForming.LongCoreUpper

theorem zero_hub_score (first middle last : Cell)
    (hfirst : Valid first 0 0) (hmiddle : Valid middle 0 0)
    (hlast : Valid last 0 0) :
    3 + first.weight + middle.weight + last.weight ≤ 12 :=
  Omega.StarForming.CellScore.zero_hub_score first middle last hfirst hmiddle hlast

theorem closed_two_hub_score (first middle last : Cell)
    (hfirst : Valid first 1 1) (hmiddle : Valid middle 1 1)
    (hlast : Valid last 1 1) (hfirstAcross : Across first middle)
    (hlastAcross : Across middle last)
    (hclosedHigh : last.highRight + first.highLeft + first.highRight ≤ 2) :
    3 + first.weight + middle.weight + last.weight + 2 ≤ 12 :=
  Omega.StarForming.CellScore.closed_two_hub_score first middle last hfirst hmiddle hlast
    hfirstAcross hlastAcross hclosedHigh

end D5.S3.Combinatorics.Graph.StarForming.ClosedHighCycle
