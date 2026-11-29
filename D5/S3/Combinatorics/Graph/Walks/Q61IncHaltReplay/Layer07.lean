/- GID: D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Layer07
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Layer07
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Combinatorics/Graph/Walks/Q61IncHaltExactValue.exact_horizons; premises=D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Layer07.concreteLayer7
   digest: Kernel replay of layer 7 of the guarded increment-halt certificate. -/
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay.Data

namespace Q61IncHaltLossCertificate

set_option Elab.async false
set_option maxRecDepth 4096

private theorem p_0 : checkChunk 7 .p 0 32 = true := by
  decide +kernel

private theorem p_32 : checkChunk 7 .p 32 32 = true := by
  decide +kernel

private theorem p_64 : checkChunk 7 .p 64 22 = true := by
  decide +kernel

private theorem bucket_p : checkChunk 7 .p 0 (replaySize 7 .p) = true := by
  rw [show replaySize 7 .p = 86 by decide +kernel]
  have h64 : checkChunk 7 .p 0 64 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 7 .p 0 32 32 p_0
        (by simpa only [Nat.zero_add] using p_32))
  have h86 : checkChunk 7 .p 0 86 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 7 .p 0 64 22 h64
        (by simpa only [Nat.zero_add] using p_64))
  exact h86

private theorem x_0 : checkChunk 7 .x 0 32 = true := by
  decide +kernel

private theorem x_32 : checkChunk 7 .x 32 32 = true := by
  decide +kernel

private theorem x_64 : checkChunk 7 .x 64 32 = true := by
  decide +kernel

private theorem x_96 : checkChunk 7 .x 96 32 = true := by
  decide +kernel

private theorem x_128 : checkChunk 7 .x 128 32 = true := by
  decide +kernel

private theorem x_160 : checkChunk 7 .x 160 32 = true := by
  decide +kernel

private theorem x_192 : checkChunk 7 .x 192 32 = true := by
  decide +kernel

private theorem x_224 : checkChunk 7 .x 224 32 = true := by
  decide +kernel

private theorem x_256 : checkChunk 7 .x 256 32 = true := by
  decide +kernel

private theorem x_288 : checkChunk 7 .x 288 4 = true := by
  decide +kernel

private theorem bucket_x : checkChunk 7 .x 0 (replaySize 7 .x) = true := by
  rw [show replaySize 7 .x = 292 by decide +kernel]
  have h64 : checkChunk 7 .x 0 64 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 7 .x 0 32 32 x_0
        (by simpa only [Nat.zero_add] using x_32))
  have h96 : checkChunk 7 .x 0 96 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 7 .x 0 64 32 h64
        (by simpa only [Nat.zero_add] using x_64))
  have h128 : checkChunk 7 .x 0 128 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 7 .x 0 96 32 h96
        (by simpa only [Nat.zero_add] using x_96))
  have h160 : checkChunk 7 .x 0 160 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 7 .x 0 128 32 h128
        (by simpa only [Nat.zero_add] using x_128))
  have h192 : checkChunk 7 .x 0 192 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 7 .x 0 160 32 h160
        (by simpa only [Nat.zero_add] using x_160))
  have h224 : checkChunk 7 .x 0 224 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 7 .x 0 192 32 h192
        (by simpa only [Nat.zero_add] using x_192))
  have h256 : checkChunk 7 .x 0 256 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 7 .x 0 224 32 h224
        (by simpa only [Nat.zero_add] using x_224))
  have h288 : checkChunk 7 .x 0 288 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 7 .x 0 256 32 h256
        (by simpa only [Nat.zero_add] using x_256))
  have h292 : checkChunk 7 .x 0 292 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 7 .x 0 288 4 h288
        (by simpa only [Nat.zero_add] using x_288))
  exact h292

private theorem y_0 : checkChunk 7 .y 0 32 = true := by
  decide +kernel

private theorem y_32 : checkChunk 7 .y 32 32 = true := by
  decide +kernel

private theorem y_64 : checkChunk 7 .y 64 32 = true := by
  decide +kernel

private theorem y_96 : checkChunk 7 .y 96 32 = true := by
  decide +kernel

private theorem y_128 : checkChunk 7 .y 128 26 = true := by
  decide +kernel

private theorem bucket_y : checkChunk 7 .y 0 (replaySize 7 .y) = true := by
  rw [show replaySize 7 .y = 154 by decide +kernel]
  have h64 : checkChunk 7 .y 0 64 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 7 .y 0 32 32 y_0
        (by simpa only [Nat.zero_add] using y_32))
  have h96 : checkChunk 7 .y 0 96 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 7 .y 0 64 32 h64
        (by simpa only [Nat.zero_add] using y_64))
  have h128 : checkChunk 7 .y 0 128 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 7 .y 0 96 32 h96
        (by simpa only [Nat.zero_add] using y_96))
  have h154 : checkChunk 7 .y 0 154 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 7 .y 0 128 26 h128
        (by simpa only [Nat.zero_add] using y_128))
  exact h154

private theorem seed_0 : checkChunk 7 .seed 0 32 = true := by
  decide +kernel

private theorem seed_32 : checkChunk 7 .seed 32 32 = true := by
  decide +kernel

private theorem seed_64 : checkChunk 7 .seed 64 30 = true := by
  decide +kernel

private theorem bucket_seed : checkChunk 7 .seed 0 (replaySize 7 .seed) = true := by
  rw [show replaySize 7 .seed = 94 by decide +kernel]
  have h64 : checkChunk 7 .seed 0 64 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 7 .seed 0 32 32 seed_0
        (by simpa only [Nat.zero_add] using seed_32))
  have h94 : checkChunk 7 .seed 0 94 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 7 .seed 0 64 30 h64
        (by simpa only [Nat.zero_add] using seed_64))
  exact h94

private theorem q0_0 : checkChunk 7 .q0 0 32 = true := by
  decide +kernel

private theorem q0_32 : checkChunk 7 .q0 32 32 = true := by
  decide +kernel

private theorem q0_64 : checkChunk 7 .q0 64 6 = true := by
  decide +kernel

private theorem bucket_q0 : checkChunk 7 .q0 0 (replaySize 7 .q0) = true := by
  rw [show replaySize 7 .q0 = 70 by decide +kernel]
  have h64 : checkChunk 7 .q0 0 64 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 7 .q0 0 32 32 q0_0
        (by simpa only [Nat.zero_add] using q0_32))
  have h70 : checkChunk 7 .q0 0 70 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 7 .q0 0 64 6 h64
        (by simpa only [Nat.zero_add] using q0_64))
  exact h70

private theorem left_0 : checkChunk 7 .left 0 32 = true := by
  decide +kernel

private theorem left_32 : checkChunk 7 .left 32 32 = true := by
  decide +kernel

private theorem left_64 : checkChunk 7 .left 64 8 = true := by
  decide +kernel

private theorem bucket_left : checkChunk 7 .left 0 (replaySize 7 .left) = true := by
  rw [show replaySize 7 .left = 72 by decide +kernel]
  have h64 : checkChunk 7 .left 0 64 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 7 .left 0 32 32 left_0
        (by simpa only [Nat.zero_add] using left_32))
  have h72 : checkChunk 7 .left 0 72 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 7 .left 0 64 8 h64
        (by simpa only [Nat.zero_add] using left_64))
  exact h72

private theorem right_0 : checkChunk 7 .right 0 11 = true := by
  decide +kernel

private theorem bucket_right : checkChunk 7 .right 0 (replaySize 7 .right) = true := by
  rw [show replaySize 7 .right = 11 by decide +kernel]
  exact right_0

private theorem halt_0 : checkChunk 7 .halt 0 12 = true := by
  decide +kernel

private theorem bucket_halt : checkChunk 7 .halt 0 (replaySize 7 .halt) = true := by
  rw [show replaySize 7 .halt = 12 by decide +kernel]
  exact halt_0

theorem concreteLayer7 :
    checkLayer 7 (concreteFrontier 7) (concreteFrontier 8)
      (concreteHints 7) = true := by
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
  | halt => exact bucket_halt
  | cleanup => decide +kernel

#print axioms concreteLayer7

end Q61IncHaltLossCertificate
