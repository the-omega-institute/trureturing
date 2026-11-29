/- GID: D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Layer04
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Layer04
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Combinatorics/Graph/Walks/Q61IncHaltExactValue.exact_horizons; premises=D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Layer04.concreteLayer4
   digest: Kernel replay of layer 4 of the guarded increment-halt certificate. -/
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay.Data

namespace Q61IncHaltLossCertificate

set_option Elab.async false
set_option maxRecDepth 4096

private theorem p_0 : checkChunk 4 .p 0 32 = true := by
  decide +kernel

private theorem p_32 : checkChunk 4 .p 32 5 = true := by
  decide +kernel

private theorem bucket_p : checkChunk 4 .p 0 (replaySize 4 .p) = true := by
  rw [show replaySize 4 .p = 37 by decide +kernel]
  have h37 : checkChunk 4 .p 0 37 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 4 .p 0 32 5 p_0
        (by simpa only [Nat.zero_add] using p_32))
  exact h37

private theorem x_0 : checkChunk 4 .x 0 32 = true := by
  decide +kernel

private theorem x_32 : checkChunk 4 .x 32 32 = true := by
  decide +kernel

private theorem x_64 : checkChunk 4 .x 64 13 = true := by
  decide +kernel

private theorem bucket_x : checkChunk 4 .x 0 (replaySize 4 .x) = true := by
  rw [show replaySize 4 .x = 77 by decide +kernel]
  have h64 : checkChunk 4 .x 0 64 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 4 .x 0 32 32 x_0
        (by simpa only [Nat.zero_add] using x_32))
  have h77 : checkChunk 4 .x 0 77 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 4 .x 0 64 13 h64
        (by simpa only [Nat.zero_add] using x_64))
  exact h77

private theorem y_0 : checkChunk 4 .y 0 32 = true := by
  decide +kernel

private theorem y_32 : checkChunk 4 .y 32 12 = true := by
  decide +kernel

private theorem bucket_y : checkChunk 4 .y 0 (replaySize 4 .y) = true := by
  rw [show replaySize 4 .y = 44 by decide +kernel]
  have h44 : checkChunk 4 .y 0 44 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 4 .y 0 32 12 y_0
        (by simpa only [Nat.zero_add] using y_32))
  exact h44

private theorem seed_0 : checkChunk 4 .seed 0 20 = true := by
  decide +kernel

private theorem bucket_seed : checkChunk 4 .seed 0 (replaySize 4 .seed) = true := by
  rw [show replaySize 4 .seed = 20 by decide +kernel]
  exact seed_0

private theorem q0_0 : checkChunk 4 .q0 0 6 = true := by
  decide +kernel

private theorem bucket_q0 : checkChunk 4 .q0 0 (replaySize 4 .q0) = true := by
  rw [show replaySize 4 .q0 = 6 by decide +kernel]
  exact q0_0

theorem concreteLayer4 :
    checkLayer 4 (concreteFrontier 4) (concreteFrontier 5)
      (concreteHints 4) = true := by
  apply checkLayer_of_chunks
  intro p
  cases p with
  | p => exact bucket_p
  | x => exact bucket_x
  | y => exact bucket_y
  | seed => exact bucket_seed
  | q0 => exact bucket_q0
  | left => decide +kernel
  | right => decide +kernel
  | halt => decide +kernel
  | cleanup => decide +kernel

#print axioms concreteLayer4

end Q61IncHaltLossCertificate
