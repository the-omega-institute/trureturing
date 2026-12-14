/- GID: D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Seven/Marked7By7
   generality: I
   mirror-B: none(waiver:internal-certificate-replay)
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=certified-instance; basis=refutes=gid:D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Seven/Marked7By7.claim7x7; result=D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Seven/Marked7By7.case7x7; claim=D5/S3/Combinatorics/Graph/Coloring/ShahCyclePendant/Seven/Marked7By7.claim7x7
   digest: Marked matrix exclusion for counts (7, 7). -/

import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven.Matrix
import D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven.TraceData.Marked7By7

/-! Marked matrix exclusion for counts (7, 7). -/

namespace D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven

open TraceData

/-- Existence of an avoiding width-twelve matrix for mark counts (7, 7). -/
def claim7x7 : Prop := ∃ red : Fin 8 → Fin 12 → Bool, AvoidingMatrix 7 7 red

set_option maxHeartbeats 0 in
set_option maxRecDepth 100000 in
set_option Elab.async false in
/-- The width-twelve marked matrix exclusion for counts (7, 7). -/
theorem case7x7 : ¬ claim7x7 :=
  fun ⟨red, avoid⟩ =>
    (shah_seven_lrat 7 7
      [marked7By7Witness1]
      [marked7By7Trace1, marked7By7Trace2, marked7By7Trace3, marked7By7Trace4, marked7By7Trace5, marked7By7Trace6, marked7By7Trace7, marked7By7Trace8, marked7By7Trace9, marked7By7Trace10]) red avoid

end D5.S3.Combinatorics.Graph.Coloring.ShahCyclePendant.Seven
