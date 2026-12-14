/- GID: D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Seven/Marked4By10
   generality: I
   mirror-B: none(waiver:internal-certificate-replay)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Seven/Marked4By10.claim4x10; result=D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Seven/Marked4By10.case4x10; claim=D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Seven/Marked4By10.claim4x10
   digest: Marked matrix exclusion for counts (4, 10). -/

import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven.Matrix
import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven.TraceData.Marked4By10

/-! Marked matrix exclusion for counts (4, 10). -/

namespace D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven

open TraceData

/-- Existence of an avoiding width-twelve matrix for mark counts (4, 10). -/
def claim4x10 : Prop := ∃ red : Fin 8 → Fin 12 → Bool, AvoidingMatrix 4 10 red

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option Elab.async false in
/-- The width-twelve marked matrix exclusion for counts (4, 10). -/
theorem case4x10 : ¬ claim4x10 :=
  fun ⟨red, avoid⟩ =>
    (shah_seven_lrat 4 10
      [marked4By10Witness1]
      [marked4By10Trace1, marked4By10Trace2]) red avoid

end D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven
