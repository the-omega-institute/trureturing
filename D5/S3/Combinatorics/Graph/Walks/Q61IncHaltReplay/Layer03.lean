/- GID: D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Layer03
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Layer03
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Combinatorics/Graph/Walks/Q61IncHaltExactValue.exact_horizons; premises=D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Layer03.concreteLayer3
   digest: Kernel replay of layer 3 of the guarded increment-halt certificate. -/
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay.Data

namespace Q61IncHaltLossCertificate

set_option Elab.async false
set_option maxRecDepth 4096

private theorem p_0 : checkChunk 3 .p 0 26 = true := by
  decide +kernel

private theorem bucket_p : checkChunk 3 .p 0 (replaySize 3 .p) = true := by
  rw [show replaySize 3 .p = 26 by decide +kernel]
  exact p_0

private theorem x_0 : checkChunk 3 .x 0 32 = true := by
  decide +kernel

private theorem x_32 : checkChunk 3 .x 32 12 = true := by
  decide +kernel

private theorem bucket_x : checkChunk 3 .x 0 (replaySize 3 .x) = true := by
  rw [show replaySize 3 .x = 44 by decide +kernel]
  have h44 : checkChunk 3 .x 0 44 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 3 .x 0 32 12 x_0
        (by simpa only [Nat.zero_add] using x_32))
  exact h44

private theorem y_0 : checkChunk 3 .y 0 22 = true := by
  decide +kernel

private theorem bucket_y : checkChunk 3 .y 0 (replaySize 3 .y) = true := by
  rw [show replaySize 3 .y = 22 by decide +kernel]
  exact y_0

private theorem seed_0 : checkChunk 3 .seed 0 6 = true := by
  decide +kernel

private theorem bucket_seed : checkChunk 3 .seed 0 (replaySize 3 .seed) = true := by
  rw [show replaySize 3 .seed = 6 by decide +kernel]
  exact seed_0

theorem concreteLayer3 :
    checkLayer 3 (concreteFrontier 3) (concreteFrontier 4)
      (concreteHints 3) = true := by
  apply checkLayer_of_chunks
  intro p
  cases p with
  | p => exact bucket_p
  | x => exact bucket_x
  | y => exact bucket_y
  | seed => exact bucket_seed
  | q0 => decide +kernel
  | left => decide +kernel
  | right => decide +kernel
  | halt => decide +kernel
  | cleanup => decide +kernel

#print axioms concreteLayer3

end Q61IncHaltLossCertificate
