/- GID: D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Depth00
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Depth00
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: none
   digest: Packed increment-halt certificate inputs at depth 0. -/
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltPeriods

namespace Q61IncHaltLossCertificate.ReplayData

open Q61IncHaltPeriods

set_option linter.style.longLine.maxLineLength 340

def hintWords00 : Phase → Array Nat
  | .p => #[
    0x20070180501003008010000a0240801c06000050100300801
  ]
  | _ => #[]

end Q61IncHaltLossCertificate.ReplayData
