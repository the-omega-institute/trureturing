/- GID: D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Layer05
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Layer05
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Combinatorics/Graph/Walks/Q61IncHaltExactValue.exact_horizons; premises=D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Layer05.concreteLayer5
   digest: Kernel replay of layer 5 of the guarded increment-halt certificate. -/
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay.Data

namespace Q61IncHaltLossCertificate

set_option Elab.async false
set_option maxRecDepth 4096

private theorem p_0 : checkChunk 5 .p 0 32 = true := by
  decide +kernel

private theorem p_32 : checkChunk 5 .p 32 23 = true := by
  decide +kernel

private theorem bucket_p : checkChunk 5 .p 0 (replaySize 5 .p) = true := by
  rw [show replaySize 5 .p = 55 by decide +kernel]
  have h55 : checkChunk 5 .p 0 55 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 5 .p 0 32 23 p_0
        (by simpa only [Nat.zero_add] using p_32))
  exact h55

private theorem x_0 : checkChunk 5 .x 0 32 = true := by
  decide +kernel

private theorem x_32 : checkChunk 5 .x 32 32 = true := by
  decide +kernel

private theorem x_64 : checkChunk 5 .x 64 32 = true := by
  decide +kernel

private theorem x_96 : checkChunk 5 .x 96 31 = true := by
  decide +kernel

private theorem bucket_x : checkChunk 5 .x 0 (replaySize 5 .x) = true := by
  rw [show replaySize 5 .x = 127 by decide +kernel]
  have h64 : checkChunk 5 .x 0 64 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 5 .x 0 32 32 x_0
        (by simpa only [Nat.zero_add] using x_32))
  have h96 : checkChunk 5 .x 0 96 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 5 .x 0 64 32 h64
        (by simpa only [Nat.zero_add] using x_64))
  have h127 : checkChunk 5 .x 0 127 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 5 .x 0 96 31 h96
        (by simpa only [Nat.zero_add] using x_96))
  exact h127

private theorem y_0 : checkChunk 5 .y 0 32 = true := by
  decide +kernel

private theorem y_32 : checkChunk 5 .y 32 32 = true := by
  decide +kernel

private theorem y_64 : checkChunk 5 .y 64 4 = true := by
  decide +kernel

private theorem bucket_y : checkChunk 5 .y 0 (replaySize 5 .y) = true := by
  rw [show replaySize 5 .y = 68 by decide +kernel]
  have h64 : checkChunk 5 .y 0 64 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 5 .y 0 32 32 y_0
        (by simpa only [Nat.zero_add] using y_32))
  have h68 : checkChunk 5 .y 0 68 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 5 .y 0 64 4 h64
        (by simpa only [Nat.zero_add] using y_64))
  exact h68

private theorem seed_0 : checkChunk 5 .seed 0 32 = true := by
  decide +kernel

private theorem seed_32 : checkChunk 5 .seed 32 6 = true := by
  decide +kernel

private theorem bucket_seed : checkChunk 5 .seed 0 (replaySize 5 .seed) = true := by
  rw [show replaySize 5 .seed = 38 by decide +kernel]
  have h38 : checkChunk 5 .seed 0 38 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 5 .seed 0 32 6 seed_0
        (by simpa only [Nat.zero_add] using seed_32))
  exact h38

private theorem q0_0 : checkChunk 5 .q0 0 22 = true := by
  decide +kernel

private theorem bucket_q0 : checkChunk 5 .q0 0 (replaySize 5 .q0) = true := by
  rw [show replaySize 5 .q0 = 22 by decide +kernel]
  exact q0_0

private theorem left_0 : checkChunk 5 .left 0 12 = true := by
  decide +kernel

private theorem bucket_left : checkChunk 5 .left 0 (replaySize 5 .left) = true := by
  rw [show replaySize 5 .left = 12 by decide +kernel]
  exact left_0

theorem concreteLayer5 :
    checkLayer 5 (concreteFrontier 5) (concreteFrontier 6)
      (concreteHints 5) = true := by
  apply checkLayer_of_chunks
  intro p
  cases p with
  | p => exact bucket_p
  | x => exact bucket_x
  | y => exact bucket_y
  | seed => exact bucket_seed
  | q0 => exact bucket_q0
  | left => exact bucket_left
  | right => decide +kernel
  | halt => decide +kernel
  | cleanup => decide +kernel

#print axioms concreteLayer5

end Q61IncHaltLossCertificate
