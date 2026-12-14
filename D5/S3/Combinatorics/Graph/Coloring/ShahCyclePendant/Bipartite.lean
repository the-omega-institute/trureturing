/- GID: D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Bipartite
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Bipartite
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: A red seven-vertex path or blue octagon in every eight-by-six crossing. -/

import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Replay
import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.TraceData.BipartiteClauses1
import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.TraceData.BipartiteClauses2
import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.TraceData.BipartiteTrace1
import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.TraceData.BipartiteTrace2

/-! The finite alternative in the high-degree reduction. -/

namespace D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant

open TraceData

set_option maxHeartbeats 0 in
-- Replay checks the entire LRAT trace and every initial-clause witness.
set_option maxRecDepth 4096 in
/-- Every red-blue coloring of the eight-by-six crossing has a red seven-vertex path
with both ends on the eight-vertex side or an alternating blue octagon. -/
theorem bipartiteAlternative : BipartiteAlternative :=
  shah_bipartite_lrat
    [bipartiteClauses1, bipartiteClauses2]
    [bipartiteTrace1, bipartiteTrace2]

end D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant
