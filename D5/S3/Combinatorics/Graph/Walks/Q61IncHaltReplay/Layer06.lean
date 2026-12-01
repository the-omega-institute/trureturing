/- GID: D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Layer06
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Layer06
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Combinatorics/Graph/Walks/Q61IncHaltExactValue.exact_horizons; premises=D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Layer06.concreteLayer6
   digest: Kernel replay of layer 6 of the guarded increment-halt certificate. -/
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay.Data

namespace Q61IncHaltLossCertificate

set_option Elab.async false
set_option maxRecDepth 4096

private theorem p_0 : checkChunk 6 .p 0 32 = true := by
  decide +kernel

private theorem p_32 : checkChunk 6 .p 32 32 = true := by
  decide +kernel

private theorem p_64 : checkChunk 6 .p 64 5 = true := by
  decide +kernel

private theorem bucket_p : checkChunk 6 .p 0 (replaySize 6 .p) = true := by
  rw [show replaySize 6 .p = 69 by decide +kernel]
  have h64 : checkChunk 6 .p 0 64 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 6 .p 0 32 32 p_0
        (by simpa only [Nat.zero_add] using p_32))
  have h69 : checkChunk 6 .p 0 69 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 6 .p 0 64 5 h64
        (by simpa only [Nat.zero_add] using p_64))
  exact h69

private theorem x_0 : checkChunk 6 .x 0 32 = true := by
  decide +kernel

private theorem x_32 : checkChunk 6 .x 32 32 = true := by
  decide +kernel

private theorem x_64 : checkChunk 6 .x 64 32 = true := by
  decide +kernel

private theorem x_96 : checkChunk 6 .x 96 32 = true := by
  decide +kernel

private theorem x_128 : checkChunk 6 .x 128 32 = true := by
  decide +kernel

private theorem x_160 : checkChunk 6 .x 160 32 = true := by
  decide +kernel

private theorem x_192 : checkChunk 6 .x 192 7 = true := by
  decide +kernel

private theorem bucket_x : checkChunk 6 .x 0 (replaySize 6 .x) = true := by
  rw [show replaySize 6 .x = 199 by decide +kernel]
  have h64 : checkChunk 6 .x 0 64 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 6 .x 0 32 32 x_0
        (by simpa only [Nat.zero_add] using x_32))
  have h96 : checkChunk 6 .x 0 96 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 6 .x 0 64 32 h64
        (by simpa only [Nat.zero_add] using x_64))
  have h128 : checkChunk 6 .x 0 128 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 6 .x 0 96 32 h96
        (by simpa only [Nat.zero_add] using x_96))
  have h160 : checkChunk 6 .x 0 160 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 6 .x 0 128 32 h128
        (by simpa only [Nat.zero_add] using x_128))
  have h192 : checkChunk 6 .x 0 192 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 6 .x 0 160 32 h160
        (by simpa only [Nat.zero_add] using x_160))
  have h199 : checkChunk 6 .x 0 199 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 6 .x 0 192 7 h192
        (by simpa only [Nat.zero_add] using x_192))
  exact h199

private theorem y_0 : checkChunk 6 .y 0 32 = true := by
  decide +kernel

private theorem y_32 : checkChunk 6 .y 32 32 = true := by
  decide +kernel

private theorem y_64 : checkChunk 6 .y 64 32 = true := by
  decide +kernel

private theorem y_96 : checkChunk 6 .y 96 6 = true := by
  decide +kernel

private theorem bucket_y : checkChunk 6 .y 0 (replaySize 6 .y) = true := by
  rw [show replaySize 6 .y = 102 by decide +kernel]
  have h64 : checkChunk 6 .y 0 64 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 6 .y 0 32 32 y_0
        (by simpa only [Nat.zero_add] using y_32))
  have h96 : checkChunk 6 .y 0 96 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 6 .y 0 64 32 h64
        (by simpa only [Nat.zero_add] using y_64))
  have h102 : checkChunk 6 .y 0 102 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 6 .y 0 96 6 h96
        (by simpa only [Nat.zero_add] using y_96))
  exact h102

private theorem seed_0 : checkChunk 6 .seed 0 32 = true := by
  decide +kernel

private theorem seed_32 : checkChunk 6 .seed 32 32 = true := by
  decide +kernel

private theorem bucket_seed : checkChunk 6 .seed 0 (replaySize 6 .seed) = true := by
  rw [show replaySize 6 .seed = 64 by decide +kernel]
  have h64 : checkChunk 6 .seed 0 64 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 6 .seed 0 32 32 seed_0
        (by simpa only [Nat.zero_add] using seed_32))
  exact h64

private theorem q0_0 : checkChunk 6 .q0 0 32 = true := by
  decide +kernel

private theorem q0_32 : checkChunk 6 .q0 32 10 = true := by
  decide +kernel

private theorem bucket_q0 : checkChunk 6 .q0 0 (replaySize 6 .q0) = true := by
  rw [show replaySize 6 .q0 = 42 by decide +kernel]
  have h42 : checkChunk 6 .q0 0 42 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 6 .q0 0 32 10 q0_0
        (by simpa only [Nat.zero_add] using q0_32))
  exact h42

private theorem left_0 : checkChunk 6 .left 0 30 = true := by
  decide +kernel

private theorem bucket_left : checkChunk 6 .left 0 (replaySize 6 .left) = true := by
  rw [show replaySize 6 .left = 30 by decide +kernel]
  exact left_0

private theorem right_0 : checkChunk 6 .right 0 6 = true := by
  decide +kernel

private theorem bucket_right : checkChunk 6 .right 0 (replaySize 6 .right) = true := by
  rw [show replaySize 6 .right = 6 by decide +kernel]
  exact right_0

theorem concreteLayer6 :
    checkLayer 6 (concreteFrontier 6) (concreteFrontier 7)
      (concreteHints 6) = true := by
  apply checkLayer_of_chunks
  intro p
  cases p with
  | p => exact bucket_p
  | x => exact bucket_x
  | y => exact bucket_y
  | seed => exact bucket_seed
  | q0 => exact bucket_q0
  | left => exact bucket_left
  | right => exact bucket_right
  | halt => decide +kernel
  | cleanup => decide +kernel

#print axioms concreteLayer6

end Q61IncHaltLossCertificate
