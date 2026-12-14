/- GID: D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Seven/Marked5By9
   generality: I
   mirror-B: none(waiver:internal-certificate-replay)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Marked matrix exclusion for counts (5, 9). -/

import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven.Matrix
import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven.TraceData.Marked5By9

/-! Marked matrix exclusion for counts (5, 9). -/

namespace D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven

open TraceData

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option Elab.async false in
/-- The width-twelve marked matrix exclusion for counts (5, 9). -/
theorem case5x9 : ∀ red : Fin 8 → Fin 12 → Bool, ¬ AvoidingMatrix 5 9 red :=
  shah_seven_lrat 5 9
    [marked5By9Witness1]
    [marked5By9Trace1, marked5By9Trace2, marked5By9Trace3]

end D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven
