/- GID: D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Seven/Marked4By8
   generality: I
   mirror-B: none(waiver:internal-certificate-replay)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Marked matrix exclusion for counts (4, 8). -/

import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven.Matrix
import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven.TraceData.Marked4By8

/-! Marked matrix exclusion for counts (4, 8). -/

namespace D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven

open TraceData

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option Elab.async false in
/-- The width-twelve marked matrix exclusion for counts (4, 8). -/
theorem case4x8 : ∀ red : Fin 8 → Fin 12 → Bool, ¬ AvoidingMatrix 4 8 red :=
  shah_seven_lrat 4 8
    [marked4By8Witness1]
    [marked4By8Trace1, marked4By8Trace2, marked4By8Trace3, marked4By8Trace4, marked4By8Trace5]

end D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven
