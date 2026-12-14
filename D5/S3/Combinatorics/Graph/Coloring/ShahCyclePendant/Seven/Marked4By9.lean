/- GID: D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Seven/Marked4By9
   generality: I
   mirror-B: none(waiver:internal-certificate-replay)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Seven/Marked4By9.claim4x9; result=D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Seven/Marked4By9.case4x9; claim=D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Seven/Marked4By9.claim4x9
   digest: Marked matrix exclusion for counts (4, 9). -/

import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven.Matrix
import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven.TraceData.Marked4By9

/-! Marked matrix exclusion for counts (4, 9). -/

namespace D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven

open TraceData

/-- Existence of an avoiding width-twelve matrix for mark counts (4, 9). -/
def claim4x9 : Prop := ∃ red : Fin 8 → Fin 12 → Bool, AvoidingMatrix 4 9 red

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option Elab.async false in
/-- The width-twelve marked matrix exclusion for counts (4, 9). -/
theorem case4x9 : ¬ claim4x9 :=
  fun ⟨red, avoid⟩ =>
    (shah_seven_lrat 4 9
      [marked4By9Witness1]
      [marked4By9Trace1, marked4By9Trace2, marked4By9Trace3]) red avoid

end D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven
