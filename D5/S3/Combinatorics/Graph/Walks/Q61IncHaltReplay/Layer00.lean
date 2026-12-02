/- GID: D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Layer00
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Layer00
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Combinatorics/Graph/Walks/Q61IncHaltExactValue.exact_horizons; premises=D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Layer00.concreteLayer0
   digest: Kernel replay of layer 0 of the guarded increment-halt certificate. -/
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay.Data

namespace Q61IncHaltLossCertificate

set_option Elab.async false
set_option maxRecDepth 4096

private theorem p_0 : checkChunk 0 .p 0 1 = true := by
  decide +kernel

private theorem bucket_p : checkChunk 0 .p 0 (replaySize 0 .p) = true := by
  rw [show replaySize 0 .p = 1 by decide +kernel]
  exact p_0

theorem concreteLayer0 :
    checkLayer 0 (concreteFrontier 0) (concreteFrontier 1)
      (concreteHints 0) = true := by
  apply checkLayer_of_chunks
  intro p
  cases p with
  | p => exact bucket_p
  | x => decide +kernel
  | y => decide +kernel
  | seed => decide +kernel
  | q0 => decide +kernel
  | left => decide +kernel
  | right => decide +kernel
  | halt => decide +kernel
  | cleanup => decide +kernel

#print axioms concreteLayer0

end Q61IncHaltLossCertificate
