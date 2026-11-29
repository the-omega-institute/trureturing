/- GID: D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Layer01
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Layer01
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Combinatorics/Graph/Walks/Q61IncHaltExactValue.exact_horizons; premises=D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Layer01.concreteLayer1
   digest: Kernel replay of layer 1 of the guarded increment-halt certificate. -/
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay.Data

namespace Q61IncHaltLossCertificate

set_option Elab.async false
set_option maxRecDepth 4096

private theorem p_0 : checkChunk 1 .p 0 10 = true := by
  decide +kernel

private theorem bucket_p : checkChunk 1 .p 0 (replaySize 1 .p) = true := by
  rw [show replaySize 1 .p = 10 by decide +kernel]
  exact p_0

private theorem x_0 : checkChunk 1 .x 0 8 = true := by
  decide +kernel

private theorem bucket_x : checkChunk 1 .x 0 (replaySize 1 .x) = true := by
  rw [show replaySize 1 .x = 8 by decide +kernel]
  exact x_0

theorem concreteLayer1 :
    checkLayer 1 (concreteFrontier 1) (concreteFrontier 2)
      (concreteHints 1) = true := by
  apply checkLayer_of_chunks
  intro p
  cases p with
  | p => exact bucket_p
  | x => exact bucket_x
  | y => decide +kernel
  | seed => decide +kernel
  | q0 => decide +kernel
  | left => decide +kernel
  | right => decide +kernel
  | halt => decide +kernel
  | cleanup => decide +kernel

#print axioms concreteLayer1

end Q61IncHaltLossCertificate
