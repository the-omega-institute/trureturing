/- GID: D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Layer09
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Layer09
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Combinatorics/Graph/Walks/Q61IncHaltExactValue.exact_horizons; premises=D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Layer09.concreteLayer9
   digest: Kernel replay of layer 9 of the guarded increment-halt certificate. -/
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay.Data

namespace Q61IncHaltLossCertificate

set_option Elab.async false
set_option maxRecDepth 4096

private theorem p_0 : checkChunk 9 .p 0 32 = true := by
  decide +kernel

private theorem p_32 : checkChunk 9 .p 32 32 = true := by
  decide +kernel

private theorem p_64 : checkChunk 9 .p 64 32 = true := by
  decide +kernel

private theorem p_96 : checkChunk 9 .p 96 26 = true := by
  decide +kernel

private theorem bucket_p : checkChunk 9 .p 0 (replaySize 9 .p) = true := by
  rw [show replaySize 9 .p = 122 by decide +kernel]
  have h64 : checkChunk 9 .p 0 64 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 9 .p 0 32 32 p_0
        (by simpa only [Nat.zero_add] using p_32))
  have h96 : checkChunk 9 .p 0 96 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 9 .p 0 64 32 h64
        (by simpa only [Nat.zero_add] using p_64))
  have h122 : checkChunk 9 .p 0 122 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 9 .p 0 96 26 h96
        (by simpa only [Nat.zero_add] using p_96))
  exact h122

private theorem x_0 : checkChunk 9 .x 0 32 = true := by
  decide +kernel

private theorem x_32 : checkChunk 9 .x 32 32 = true := by
  decide +kernel

private theorem x_64 : checkChunk 9 .x 64 32 = true := by
  decide +kernel

private theorem x_96 : checkChunk 9 .x 96 32 = true := by
  decide +kernel

private theorem x_128 : checkChunk 9 .x 128 32 = true := by
  decide +kernel

private theorem x_160 : checkChunk 9 .x 160 32 = true := by
  decide +kernel

private theorem x_192 : checkChunk 9 .x 192 32 = true := by
  decide +kernel

private theorem x_224 : checkChunk 9 .x 224 32 = true := by
  decide +kernel

private theorem x_256 : checkChunk 9 .x 256 32 = true := by
  decide +kernel

private theorem x_288 : checkChunk 9 .x 288 32 = true := by
  decide +kernel

private theorem x_320 : checkChunk 9 .x 320 32 = true := by
  decide +kernel

private theorem x_352 : checkChunk 9 .x 352 32 = true := by
  decide +kernel

private theorem x_384 : checkChunk 9 .x 384 32 = true := by
  decide +kernel

private theorem x_416 : checkChunk 9 .x 416 32 = true := by
  decide +kernel

private theorem x_448 : checkChunk 9 .x 448 32 = true := by
  decide +kernel

private theorem x_480 : checkChunk 9 .x 480 32 = true := by
  decide +kernel

private theorem x_512 : checkChunk 9 .x 512 32 = true := by
  decide +kernel

private theorem x_544 : checkChunk 9 .x 544 7 = true := by
  decide +kernel

private theorem bucket_x : checkChunk 9 .x 0 (replaySize 9 .x) = true := by
  rw [show replaySize 9 .x = 551 by decide +kernel]
  have h64 : checkChunk 9 .x 0 64 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 9 .x 0 32 32 x_0
        (by simpa only [Nat.zero_add] using x_32))
  have h96 : checkChunk 9 .x 0 96 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 9 .x 0 64 32 h64
        (by simpa only [Nat.zero_add] using x_64))
  have h128 : checkChunk 9 .x 0 128 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 9 .x 0 96 32 h96
        (by simpa only [Nat.zero_add] using x_96))
  have h160 : checkChunk 9 .x 0 160 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 9 .x 0 128 32 h128
        (by simpa only [Nat.zero_add] using x_128))
  have h192 : checkChunk 9 .x 0 192 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 9 .x 0 160 32 h160
        (by simpa only [Nat.zero_add] using x_160))
  have h224 : checkChunk 9 .x 0 224 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 9 .x 0 192 32 h192
        (by simpa only [Nat.zero_add] using x_192))
  have h256 : checkChunk 9 .x 0 256 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 9 .x 0 224 32 h224
        (by simpa only [Nat.zero_add] using x_224))
  have h288 : checkChunk 9 .x 0 288 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 9 .x 0 256 32 h256
        (by simpa only [Nat.zero_add] using x_256))
  have h320 : checkChunk 9 .x 0 320 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 9 .x 0 288 32 h288
        (by simpa only [Nat.zero_add] using x_288))
  have h352 : checkChunk 9 .x 0 352 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 9 .x 0 320 32 h320
        (by simpa only [Nat.zero_add] using x_320))
  have h384 : checkChunk 9 .x 0 384 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 9 .x 0 352 32 h352
        (by simpa only [Nat.zero_add] using x_352))
  have h416 : checkChunk 9 .x 0 416 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 9 .x 0 384 32 h384
        (by simpa only [Nat.zero_add] using x_384))
  have h448 : checkChunk 9 .x 0 448 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 9 .x 0 416 32 h416
        (by simpa only [Nat.zero_add] using x_416))
  have h480 : checkChunk 9 .x 0 480 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 9 .x 0 448 32 h448
        (by simpa only [Nat.zero_add] using x_448))
  have h512 : checkChunk 9 .x 0 512 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 9 .x 0 480 32 h480
        (by simpa only [Nat.zero_add] using x_480))
  have h544 : checkChunk 9 .x 0 544 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 9 .x 0 512 32 h512
        (by simpa only [Nat.zero_add] using x_512))
  have h551 : checkChunk 9 .x 0 551 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 9 .x 0 544 7 h544
        (by simpa only [Nat.zero_add] using x_544))
  exact h551

private theorem y_0 : checkChunk 9 .y 0 32 = true := by
  decide +kernel

private theorem y_32 : checkChunk 9 .y 32 32 = true := by
  decide +kernel

private theorem y_64 : checkChunk 9 .y 64 32 = true := by
  decide +kernel

private theorem y_96 : checkChunk 9 .y 96 32 = true := by
  decide +kernel

private theorem y_128 : checkChunk 9 .y 128 32 = true := by
  decide +kernel

private theorem y_160 : checkChunk 9 .y 160 32 = true := by
  decide +kernel

private theorem y_192 : checkChunk 9 .y 192 32 = true := by
  decide +kernel

private theorem y_224 : checkChunk 9 .y 224 32 = true := by
  decide +kernel

private theorem y_256 : checkChunk 9 .y 256 32 = true := by
  decide +kernel

private theorem y_288 : checkChunk 9 .y 288 1 = true := by
  decide +kernel

private theorem bucket_y : checkChunk 9 .y 0 (replaySize 9 .y) = true := by
  rw [show replaySize 9 .y = 289 by decide +kernel]
  have h64 : checkChunk 9 .y 0 64 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 9 .y 0 32 32 y_0
        (by simpa only [Nat.zero_add] using y_32))
  have h96 : checkChunk 9 .y 0 96 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 9 .y 0 64 32 h64
        (by simpa only [Nat.zero_add] using y_64))
  have h128 : checkChunk 9 .y 0 128 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 9 .y 0 96 32 h96
        (by simpa only [Nat.zero_add] using y_96))
  have h160 : checkChunk 9 .y 0 160 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 9 .y 0 128 32 h128
        (by simpa only [Nat.zero_add] using y_128))
  have h192 : checkChunk 9 .y 0 192 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 9 .y 0 160 32 h160
        (by simpa only [Nat.zero_add] using y_160))
  have h224 : checkChunk 9 .y 0 224 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 9 .y 0 192 32 h192
        (by simpa only [Nat.zero_add] using y_192))
  have h256 : checkChunk 9 .y 0 256 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 9 .y 0 224 32 h224
        (by simpa only [Nat.zero_add] using y_224))
  have h288 : checkChunk 9 .y 0 288 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 9 .y 0 256 32 h256
        (by simpa only [Nat.zero_add] using y_256))
  have h289 : checkChunk 9 .y 0 289 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 9 .y 0 288 1 h288
        (by simpa only [Nat.zero_add] using y_288))
  exact h289

private theorem seed_0 : checkChunk 9 .seed 0 32 = true := by
  decide +kernel

private theorem seed_32 : checkChunk 9 .seed 32 32 = true := by
  decide +kernel

private theorem seed_64 : checkChunk 9 .seed 64 32 = true := by
  decide +kernel

private theorem seed_96 : checkChunk 9 .seed 96 32 = true := by
  decide +kernel

private theorem seed_128 : checkChunk 9 .seed 128 12 = true := by
  decide +kernel

private theorem bucket_seed : checkChunk 9 .seed 0 (replaySize 9 .seed) = true := by
  rw [show replaySize 9 .seed = 140 by decide +kernel]
  have h64 : checkChunk 9 .seed 0 64 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 9 .seed 0 32 32 seed_0
        (by simpa only [Nat.zero_add] using seed_32))
  have h96 : checkChunk 9 .seed 0 96 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 9 .seed 0 64 32 h64
        (by simpa only [Nat.zero_add] using seed_64))
  have h128 : checkChunk 9 .seed 0 128 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 9 .seed 0 96 32 h96
        (by simpa only [Nat.zero_add] using seed_96))
  have h140 : checkChunk 9 .seed 0 140 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 9 .seed 0 128 12 h128
        (by simpa only [Nat.zero_add] using seed_128))
  exact h140

private theorem q0_0 : checkChunk 9 .q0 0 32 = true := by
  decide +kernel

private theorem q0_32 : checkChunk 9 .q0 32 32 = true := by
  decide +kernel

private theorem q0_64 : checkChunk 9 .q0 64 32 = true := by
  decide +kernel

private theorem q0_96 : checkChunk 9 .q0 96 4 = true := by
  decide +kernel

private theorem bucket_q0 : checkChunk 9 .q0 0 (replaySize 9 .q0) = true := by
  rw [show replaySize 9 .q0 = 100 by decide +kernel]
  have h64 : checkChunk 9 .q0 0 64 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 9 .q0 0 32 32 q0_0
        (by simpa only [Nat.zero_add] using q0_32))
  have h96 : checkChunk 9 .q0 0 96 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 9 .q0 0 64 32 h64
        (by simpa only [Nat.zero_add] using q0_64))
  have h100 : checkChunk 9 .q0 0 100 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 9 .q0 0 96 4 h96
        (by simpa only [Nat.zero_add] using q0_96))
  exact h100

private theorem left_0 : checkChunk 9 .left 0 32 = true := by
  decide +kernel

private theorem left_32 : checkChunk 9 .left 32 32 = true := by
  decide +kernel

private theorem left_64 : checkChunk 9 .left 64 32 = true := by
  decide +kernel

private theorem left_96 : checkChunk 9 .left 96 32 = true := by
  decide +kernel

private theorem left_128 : checkChunk 9 .left 128 32 = true := by
  decide +kernel

private theorem left_160 : checkChunk 9 .left 160 32 = true := by
  decide +kernel

private theorem left_192 : checkChunk 9 .left 192 2 = true := by
  decide +kernel

private theorem bucket_left : checkChunk 9 .left 0 (replaySize 9 .left) = true := by
  rw [show replaySize 9 .left = 194 by decide +kernel]
  have h64 : checkChunk 9 .left 0 64 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 9 .left 0 32 32 left_0
        (by simpa only [Nat.zero_add] using left_32))
  have h96 : checkChunk 9 .left 0 96 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 9 .left 0 64 32 h64
        (by simpa only [Nat.zero_add] using left_64))
  have h128 : checkChunk 9 .left 0 128 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 9 .left 0 96 32 h96
        (by simpa only [Nat.zero_add] using left_96))
  have h160 : checkChunk 9 .left 0 160 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 9 .left 0 128 32 h128
        (by simpa only [Nat.zero_add] using left_128))
  have h192 : checkChunk 9 .left 0 192 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 9 .left 0 160 32 h160
        (by simpa only [Nat.zero_add] using left_160))
  have h194 : checkChunk 9 .left 0 194 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 9 .left 0 192 2 h192
        (by simpa only [Nat.zero_add] using left_192))
  exact h194

private theorem right_0 : checkChunk 9 .right 0 32 = true := by
  decide +kernel

private theorem right_32 : checkChunk 9 .right 32 20 = true := by
  decide +kernel

private theorem bucket_right : checkChunk 9 .right 0 (replaySize 9 .right) = true := by
  rw [show replaySize 9 .right = 52 by decide +kernel]
  have h52 : checkChunk 9 .right 0 52 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 9 .right 0 32 20 right_0
        (by simpa only [Nat.zero_add] using right_32))
  exact h52

private theorem halt_0 : checkChunk 9 .halt 0 30 = true := by
  decide +kernel

private theorem bucket_halt : checkChunk 9 .halt 0 (replaySize 9 .halt) = true := by
  rw [show replaySize 9 .halt = 30 by decide +kernel]
  exact halt_0

private theorem cleanup_0 : checkChunk 9 .cleanup 0 22 = true := by
  decide +kernel

private theorem bucket_cleanup : checkChunk 9 .cleanup 0 (replaySize 9 .cleanup) = true := by
  rw [show replaySize 9 .cleanup = 22 by decide +kernel]
  exact cleanup_0

theorem concreteLayer9 :
    checkLayer 9 (concreteFrontier 9) (concreteFrontier 10)
      (concreteHints 9) = true := by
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
  | cleanup => exact bucket_cleanup

#print axioms concreteLayer9

end Q61IncHaltLossCertificate
