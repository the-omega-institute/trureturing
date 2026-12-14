/- GID: D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Seven/Marked5By8
   generality: I
   mirror-B: none(waiver:internal-certificate-replay)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Marked matrix exclusion for counts (5, 8). -/

import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven.Matrix
import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven.TraceData.Marked5By8

/-! Marked matrix exclusion for counts (5, 8). -/

namespace D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven

open TraceData

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option Elab.async false in
/-- The width-twelve marked matrix exclusion for counts (5, 8). -/
theorem case5x8 : ∀ red : Fin 8 → Fin 12 → Bool, ¬ AvoidingMatrix 5 8 red :=
  shah_seven_lrat 5 8
    [marked5By8Witness1]
    [marked5By8Trace1, marked5By8Trace2, marked5By8Trace3, marked5By8Trace4]

end D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven
