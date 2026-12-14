/- GID: D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Seven/Marked8By6
   generality: I
   mirror-B: none(waiver:internal-certificate-replay)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Marked matrix exclusion for counts (8, 6). -/

import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven.Matrix
import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven.TraceData.Marked8By6

/-! Marked matrix exclusion for counts (8, 6). -/

namespace D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven

open TraceData

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option Elab.async false in
/-- The width-twelve marked matrix exclusion for counts (8, 6). -/
theorem case8x6 : ∀ red : Fin 8 → Fin 12 → Bool, ¬ AvoidingMatrix 8 6 red :=
  shah_seven_lrat 8 6
    [marked8By6Witness1]
    [marked8By6Trace1, marked8By6Trace2, marked8By6Trace3, marked8By6Trace4, marked8By6Trace5, marked8By6Trace6, marked8By6Trace7, marked8By6Trace8, marked8By6Trace9, marked8By6Trace10]

end D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven
