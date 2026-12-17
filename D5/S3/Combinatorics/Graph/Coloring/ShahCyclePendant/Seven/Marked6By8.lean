/- GID: D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Seven/Marked6By8
   generality: I
   mirror-B: none(waiver:internal-certificate-replay)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Seven/Marked6By8.claim6x8; result=D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Seven/Marked6By8.case6x8; claim=D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Seven/Marked6By8.claim6x8
   digest: Marked matrix exclusion for counts (6, 8). -/

import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven.Matrix
import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven.TraceData.Marked6By8

/-! Marked matrix exclusion for counts (6, 8). -/

namespace D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven

open TraceData

/-- Existence of an avoiding width-twelve matrix for mark counts (6, 8). -/
def claim6x8 : Prop := ∃ red : Fin 8 → Fin 12 → Bool, AvoidingMatrix 6 8 red

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option Elab.async false in
/-- The width-twelve marked matrix exclusion for counts (6, 8). -/
theorem case6x8 : ¬ claim6x8 :=
  fun ⟨red, avoid⟩ =>
    (shah_seven_lrat 6 8
      [marked6By8Witness1]
      [marked6By8Trace1, marked6By8Trace2, marked6By8Trace3, marked6By8Trace4, marked6By8Trace5, marked6By8Trace6, marked6By8Trace7, marked6By8Trace8]) red avoid

end D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven
