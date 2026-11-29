/- GID: D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Layer02
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Layer02
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Combinatorics/Graph/Walks/Q61IncHaltExactValue.exact_horizons; premises=D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Layer02.concreteLayer2
   digest: Kernel replay of layer 2 of the guarded increment-halt certificate. -/
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay.Data

namespace Q61IncHaltLossCertificate

set_option Elab.async false
set_option maxRecDepth 4096

private theorem p_0 : checkChunk 2 .p 0 17 = true := by
  decide +kernel

private theorem bucket_p : checkChunk 2 .p 0 (replaySize 2 .p) = true := by
  rw [show replaySize 2 .p = 17 by decide +kernel]
  exact p_0

private theorem x_0 : checkChunk 2 .x 0 19 = true := by
  decide +kernel

private theorem bucket_x : checkChunk 2 .x 0 (replaySize 2 .x) = true := by
  rw [show replaySize 2 .x = 19 by decide +kernel]
  exact x_0

private theorem y_0 : checkChunk 2 .y 0 10 = true := by
  decide +kernel

private theorem bucket_y : checkChunk 2 .y 0 (replaySize 2 .y) = true := by
  rw [show replaySize 2 .y = 10 by decide +kernel]
  exact y_0

theorem concreteLayer2 :
    checkLayer 2 (concreteFrontier 2) (concreteFrontier 3)
      (concreteHints 2) = true := by
  apply checkLayer_of_chunks
  intro p
  cases p with
  | p => exact bucket_p
  | x => exact bucket_x
  | y => exact bucket_y
  | seed => decide +kernel
  | q0 => decide +kernel
  | left => decide +kernel
  | right => decide +kernel
  | halt => decide +kernel
  | cleanup => decide +kernel

#print axioms concreteLayer2

end Q61IncHaltLossCertificate
