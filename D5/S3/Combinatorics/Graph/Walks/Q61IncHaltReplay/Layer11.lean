/- GID: D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Layer11
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Layer11
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Combinatorics/Graph/Walks/Q61IncHaltExactValue.exact_horizons; premises=D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Layer11.concreteLayer11
   digest: Kernel replay of layer 11 of the guarded increment-halt certificate. -/
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay.Data

namespace Q61IncHaltLossCertificate

set_option Elab.async false
set_option maxRecDepth 4096

private theorem y_0 : checkChunk 11 .y 0 32 = true := by
  decide +kernel

private theorem y_32 : checkChunk 11 .y 32 32 = true := by
  decide +kernel

private theorem y_64 : checkChunk 11 .y 64 32 = true := by
  decide +kernel

private theorem y_96 : checkChunk 11 .y 96 32 = true := by
  decide +kernel

private theorem y_128 : checkChunk 11 .y 128 32 = true := by
  decide +kernel

private theorem y_160 : checkChunk 11 .y 160 32 = true := by
  decide +kernel

private theorem y_192 : checkChunk 11 .y 192 32 = true := by
  decide +kernel

private theorem y_224 : checkChunk 11 .y 224 32 = true := by
  decide +kernel

private theorem y_256 : checkChunk 11 .y 256 32 = true := by
  decide +kernel

private theorem y_288 : checkChunk 11 .y 288 32 = true := by
  decide +kernel

private theorem y_320 : checkChunk 11 .y 320 30 = true := by
  decide +kernel

private theorem bucket_y : checkChunk 11 .y 0 (replaySize 11 .y) = true := by
  rw [show replaySize 11 .y = 350 by decide +kernel]
  have h64 : checkChunk 11 .y 0 64 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 11 .y 0 32 32 y_0
        (by simpa only [Nat.zero_add] using y_32))
  have h96 : checkChunk 11 .y 0 96 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 11 .y 0 64 32 h64
        (by simpa only [Nat.zero_add] using y_64))
  have h128 : checkChunk 11 .y 0 128 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 11 .y 0 96 32 h96
        (by simpa only [Nat.zero_add] using y_96))
  have h160 : checkChunk 11 .y 0 160 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 11 .y 0 128 32 h128
        (by simpa only [Nat.zero_add] using y_128))
  have h192 : checkChunk 11 .y 0 192 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 11 .y 0 160 32 h160
        (by simpa only [Nat.zero_add] using y_160))
  have h224 : checkChunk 11 .y 0 224 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 11 .y 0 192 32 h192
        (by simpa only [Nat.zero_add] using y_192))
  have h256 : checkChunk 11 .y 0 256 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 11 .y 0 224 32 h224
        (by simpa only [Nat.zero_add] using y_224))
  have h288 : checkChunk 11 .y 0 288 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 11 .y 0 256 32 h256
        (by simpa only [Nat.zero_add] using y_256))
  have h320 : checkChunk 11 .y 0 320 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 11 .y 0 288 32 h288
        (by simpa only [Nat.zero_add] using y_288))
  have h350 : checkChunk 11 .y 0 350 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 11 .y 0 320 30 h320
        (by simpa only [Nat.zero_add] using y_320))
  exact h350

private theorem seed_0 : checkChunk 11 .seed 0 32 = true := by
  decide +kernel

private theorem seed_32 : checkChunk 11 .seed 32 32 = true := by
  decide +kernel

private theorem seed_64 : checkChunk 11 .seed 64 32 = true := by
  decide +kernel

private theorem seed_96 : checkChunk 11 .seed 96 32 = true := by
  decide +kernel

private theorem seed_128 : checkChunk 11 .seed 128 32 = true := by
  decide +kernel

private theorem seed_160 : checkChunk 11 .seed 160 32 = true := by
  decide +kernel

private theorem seed_192 : checkChunk 11 .seed 192 32 = true := by
  decide +kernel

private theorem seed_224 : checkChunk 11 .seed 224 12 = true := by
  decide +kernel

private theorem bucket_seed : checkChunk 11 .seed 0 (replaySize 11 .seed) = true := by
  rw [show replaySize 11 .seed = 236 by decide +kernel]
  have h64 : checkChunk 11 .seed 0 64 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 11 .seed 0 32 32 seed_0
        (by simpa only [Nat.zero_add] using seed_32))
  have h96 : checkChunk 11 .seed 0 96 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 11 .seed 0 64 32 h64
        (by simpa only [Nat.zero_add] using seed_64))
  have h128 : checkChunk 11 .seed 0 128 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 11 .seed 0 96 32 h96
        (by simpa only [Nat.zero_add] using seed_96))
  have h160 : checkChunk 11 .seed 0 160 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 11 .seed 0 128 32 h128
        (by simpa only [Nat.zero_add] using seed_128))
  have h192 : checkChunk 11 .seed 0 192 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 11 .seed 0 160 32 h160
        (by simpa only [Nat.zero_add] using seed_160))
  have h224 : checkChunk 11 .seed 0 224 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 11 .seed 0 192 32 h192
        (by simpa only [Nat.zero_add] using seed_192))
  have h236 : checkChunk 11 .seed 0 236 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 11 .seed 0 224 12 h224
        (by simpa only [Nat.zero_add] using seed_224))
  exact h236

private theorem q0_0 : checkChunk 11 .q0 0 32 = true := by
  decide +kernel

private theorem q0_32 : checkChunk 11 .q0 32 32 = true := by
  decide +kernel

private theorem q0_64 : checkChunk 11 .q0 64 32 = true := by
  decide +kernel

private theorem q0_96 : checkChunk 11 .q0 96 32 = true := by
  decide +kernel

private theorem q0_128 : checkChunk 11 .q0 128 32 = true := by
  decide +kernel

private theorem q0_160 : checkChunk 11 .q0 160 26 = true := by
  decide +kernel

private theorem bucket_q0 : checkChunk 11 .q0 0 (replaySize 11 .q0) = true := by
  rw [show replaySize 11 .q0 = 186 by decide +kernel]
  have h64 : checkChunk 11 .q0 0 64 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 11 .q0 0 32 32 q0_0
        (by simpa only [Nat.zero_add] using q0_32))
  have h96 : checkChunk 11 .q0 0 96 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 11 .q0 0 64 32 h64
        (by simpa only [Nat.zero_add] using q0_64))
  have h128 : checkChunk 11 .q0 0 128 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 11 .q0 0 96 32 h96
        (by simpa only [Nat.zero_add] using q0_96))
  have h160 : checkChunk 11 .q0 0 160 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 11 .q0 0 128 32 h128
        (by simpa only [Nat.zero_add] using q0_128))
  have h186 : checkChunk 11 .q0 0 186 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 11 .q0 0 160 26 h160
        (by simpa only [Nat.zero_add] using q0_160))
  exact h186

private theorem left_0 : checkChunk 11 .left 0 32 = true := by
  decide +kernel

private theorem left_32 : checkChunk 11 .left 32 32 = true := by
  decide +kernel

private theorem left_64 : checkChunk 11 .left 64 32 = true := by
  decide +kernel

private theorem left_96 : checkChunk 11 .left 96 32 = true := by
  decide +kernel

private theorem left_128 : checkChunk 11 .left 128 32 = true := by
  decide +kernel

private theorem left_160 : checkChunk 11 .left 160 32 = true := by
  decide +kernel

private theorem left_192 : checkChunk 11 .left 192 32 = true := by
  decide +kernel

private theorem left_224 : checkChunk 11 .left 224 32 = true := by
  decide +kernel

private theorem left_256 : checkChunk 11 .left 256 32 = true := by
  decide +kernel

private theorem left_288 : checkChunk 11 .left 288 32 = true := by
  decide +kernel

private theorem left_320 : checkChunk 11 .left 320 32 = true := by
  decide +kernel

private theorem left_352 : checkChunk 11 .left 352 12 = true := by
  decide +kernel

private theorem bucket_left : checkChunk 11 .left 0 (replaySize 11 .left) = true := by
  rw [show replaySize 11 .left = 364 by decide +kernel]
  have h64 : checkChunk 11 .left 0 64 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 11 .left 0 32 32 left_0
        (by simpa only [Nat.zero_add] using left_32))
  have h96 : checkChunk 11 .left 0 96 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 11 .left 0 64 32 h64
        (by simpa only [Nat.zero_add] using left_64))
  have h128 : checkChunk 11 .left 0 128 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 11 .left 0 96 32 h96
        (by simpa only [Nat.zero_add] using left_96))
  have h160 : checkChunk 11 .left 0 160 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 11 .left 0 128 32 h128
        (by simpa only [Nat.zero_add] using left_128))
  have h192 : checkChunk 11 .left 0 192 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 11 .left 0 160 32 h160
        (by simpa only [Nat.zero_add] using left_160))
  have h224 : checkChunk 11 .left 0 224 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 11 .left 0 192 32 h192
        (by simpa only [Nat.zero_add] using left_192))
  have h256 : checkChunk 11 .left 0 256 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 11 .left 0 224 32 h224
        (by simpa only [Nat.zero_add] using left_224))
  have h288 : checkChunk 11 .left 0 288 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 11 .left 0 256 32 h256
        (by simpa only [Nat.zero_add] using left_256))
  have h320 : checkChunk 11 .left 0 320 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 11 .left 0 288 32 h288
        (by simpa only [Nat.zero_add] using left_288))
  have h352 : checkChunk 11 .left 0 352 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 11 .left 0 320 32 h320
        (by simpa only [Nat.zero_add] using left_320))
  have h364 : checkChunk 11 .left 0 364 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 11 .left 0 352 12 h352
        (by simpa only [Nat.zero_add] using left_352))
  exact h364

private theorem right_0 : checkChunk 11 .right 0 32 = true := by
  decide +kernel

private theorem right_32 : checkChunk 11 .right 32 32 = true := by
  decide +kernel

private theorem right_64 : checkChunk 11 .right 64 32 = true := by
  decide +kernel

private theorem right_96 : checkChunk 11 .right 96 32 = true := by
  decide +kernel

private theorem right_128 : checkChunk 11 .right 128 12 = true := by
  decide +kernel

private theorem bucket_right : checkChunk 11 .right 0 (replaySize 11 .right) = true := by
  rw [show replaySize 11 .right = 140 by decide +kernel]
  have h64 : checkChunk 11 .right 0 64 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 11 .right 0 32 32 right_0
        (by simpa only [Nat.zero_add] using right_32))
  have h96 : checkChunk 11 .right 0 96 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 11 .right 0 64 32 h64
        (by simpa only [Nat.zero_add] using right_64))
  have h128 : checkChunk 11 .right 0 128 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 11 .right 0 96 32 h96
        (by simpa only [Nat.zero_add] using right_96))
  have h140 : checkChunk 11 .right 0 140 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 11 .right 0 128 12 h128
        (by simpa only [Nat.zero_add] using right_128))
  exact h140

private theorem halt_0 : checkChunk 11 .halt 0 30 = true := by
  decide +kernel

private theorem bucket_halt : checkChunk 11 .halt 0 (replaySize 11 .halt) = true := by
  rw [show replaySize 11 .halt = 30 by decide +kernel]
  exact halt_0

private theorem cleanup_0 : checkChunk 11 .cleanup 0 32 = true := by
  decide +kernel

private theorem cleanup_32 : checkChunk 11 .cleanup 32 24 = true := by
  decide +kernel

private theorem bucket_cleanup : checkChunk 11 .cleanup 0 (replaySize 11 .cleanup) = true := by
  rw [show replaySize 11 .cleanup = 56 by decide +kernel]
  have h56 : checkChunk 11 .cleanup 0 56 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 11 .cleanup 0 32 24 cleanup_0
        (by simpa only [Nat.zero_add] using cleanup_32))
  exact h56

theorem concreteLayer11 :
    checkLayer 11 (concreteFrontier 11) (concreteFrontier 12)
      (concreteHints 11) = true := by
  apply checkLayer_of_chunks
  intro p
  cases p with
  | p => decide +kernel
  | x => decide +kernel
  | y => exact bucket_y
  | seed => exact bucket_seed
  | q0 => exact bucket_q0
  | left => exact bucket_left
  | right => exact bucket_right
  | halt => exact bucket_halt
  | cleanup => exact bucket_cleanup

#print axioms concreteLayer11

end Q61IncHaltLossCertificate
