/- GID: D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Seven/Marked4By10
   generality: I
   mirror-B: none(waiver:internal-certificate-replay)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Marked matrix exclusion for counts (4, 10). -/

import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven.Matrix
import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven.TraceData.Marked4By10

/-! Marked matrix exclusion for counts (4, 10). -/

namespace D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven

open TraceData

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option Elab.async false in
/-- The width-twelve marked matrix exclusion for counts (4, 10). -/
theorem case4x10 : ∀ red : Fin 8 → Fin 12 → Bool, ¬ AvoidingMatrix 4 10 red :=
  shah_seven_lrat 4 10
    [marked4By10Witness1]
    [marked4By10Trace1, marked4By10Trace2]

end D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven
