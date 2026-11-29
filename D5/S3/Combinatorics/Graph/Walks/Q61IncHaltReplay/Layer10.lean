/- GID: D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Layer10
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Layer10
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Combinatorics/Graph/Walks/Q61IncHaltExactValue.exact_horizons; premises=D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Layer10.concreteLayer10
   digest: Kernel replay of layer 10 of the guarded increment-halt certificate. -/
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay.Data

namespace Q61IncHaltLossCertificate

set_option Elab.async false
set_option maxRecDepth 4096

private theorem x_0 : checkChunk 10 .x 0 32 = true := by
  decide +kernel

private theorem x_32 : checkChunk 10 .x 32 32 = true := by
  decide +kernel

private theorem x_64 : checkChunk 10 .x 64 32 = true := by
  decide +kernel

private theorem x_96 : checkChunk 10 .x 96 32 = true := by
  decide +kernel

private theorem x_128 : checkChunk 10 .x 128 32 = true := by
  decide +kernel

private theorem x_160 : checkChunk 10 .x 160 32 = true := by
  decide +kernel

private theorem x_192 : checkChunk 10 .x 192 32 = true := by
  decide +kernel

private theorem x_224 : checkChunk 10 .x 224 32 = true := by
  decide +kernel

private theorem x_256 : checkChunk 10 .x 256 32 = true := by
  decide +kernel

private theorem x_288 : checkChunk 10 .x 288 32 = true := by
  decide +kernel

private theorem x_320 : checkChunk 10 .x 320 32 = true := by
  decide +kernel

private theorem x_352 : checkChunk 10 .x 352 32 = true := by
  decide +kernel

private theorem x_384 : checkChunk 10 .x 384 32 = true := by
  decide +kernel

private theorem x_416 : checkChunk 10 .x 416 32 = true := by
  decide +kernel

private theorem x_448 : checkChunk 10 .x 448 32 = true := by
  decide +kernel

private theorem x_480 : checkChunk 10 .x 480 32 = true := by
  decide +kernel

private theorem x_512 : checkChunk 10 .x 512 32 = true := by
  decide +kernel

private theorem x_544 : checkChunk 10 .x 544 32 = true := by
  decide +kernel

private theorem x_576 : checkChunk 10 .x 576 32 = true := by
  decide +kernel

private theorem x_608 : checkChunk 10 .x 608 32 = true := by
  decide +kernel

private theorem x_640 : checkChunk 10 .x 640 32 = true := by
  decide +kernel

private theorem x_672 : checkChunk 10 .x 672 2 = true := by
  decide +kernel

private theorem bucket_x : checkChunk 10 .x 0 (replaySize 10 .x) = true := by
  rw [show replaySize 10 .x = 674 by decide +kernel]
  have h64 : checkChunk 10 .x 0 64 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 10 .x 0 32 32 x_0
        (by simpa only [Nat.zero_add] using x_32))
  have h96 : checkChunk 10 .x 0 96 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 10 .x 0 64 32 h64
        (by simpa only [Nat.zero_add] using x_64))
  have h128 : checkChunk 10 .x 0 128 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 10 .x 0 96 32 h96
        (by simpa only [Nat.zero_add] using x_96))
  have h160 : checkChunk 10 .x 0 160 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 10 .x 0 128 32 h128
        (by simpa only [Nat.zero_add] using x_128))
  have h192 : checkChunk 10 .x 0 192 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 10 .x 0 160 32 h160
        (by simpa only [Nat.zero_add] using x_160))
  have h224 : checkChunk 10 .x 0 224 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 10 .x 0 192 32 h192
        (by simpa only [Nat.zero_add] using x_192))
  have h256 : checkChunk 10 .x 0 256 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 10 .x 0 224 32 h224
        (by simpa only [Nat.zero_add] using x_224))
  have h288 : checkChunk 10 .x 0 288 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 10 .x 0 256 32 h256
        (by simpa only [Nat.zero_add] using x_256))
  have h320 : checkChunk 10 .x 0 320 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 10 .x 0 288 32 h288
        (by simpa only [Nat.zero_add] using x_288))
  have h352 : checkChunk 10 .x 0 352 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 10 .x 0 320 32 h320
        (by simpa only [Nat.zero_add] using x_320))
  have h384 : checkChunk 10 .x 0 384 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 10 .x 0 352 32 h352
        (by simpa only [Nat.zero_add] using x_352))
  have h416 : checkChunk 10 .x 0 416 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 10 .x 0 384 32 h384
        (by simpa only [Nat.zero_add] using x_384))
  have h448 : checkChunk 10 .x 0 448 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 10 .x 0 416 32 h416
        (by simpa only [Nat.zero_add] using x_416))
  have h480 : checkChunk 10 .x 0 480 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 10 .x 0 448 32 h448
        (by simpa only [Nat.zero_add] using x_448))
  have h512 : checkChunk 10 .x 0 512 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 10 .x 0 480 32 h480
        (by simpa only [Nat.zero_add] using x_480))
  have h544 : checkChunk 10 .x 0 544 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 10 .x 0 512 32 h512
        (by simpa only [Nat.zero_add] using x_512))
  have h576 : checkChunk 10 .x 0 576 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 10 .x 0 544 32 h544
        (by simpa only [Nat.zero_add] using x_544))
  have h608 : checkChunk 10 .x 0 608 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 10 .x 0 576 32 h576
        (by simpa only [Nat.zero_add] using x_576))
  have h640 : checkChunk 10 .x 0 640 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 10 .x 0 608 32 h608
        (by simpa only [Nat.zero_add] using x_608))
  have h672 : checkChunk 10 .x 0 672 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 10 .x 0 640 32 h640
        (by simpa only [Nat.zero_add] using x_640))
  have h674 : checkChunk 10 .x 0 674 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 10 .x 0 672 2 h672
        (by simpa only [Nat.zero_add] using x_672))
  exact h674

private theorem y_0 : checkChunk 10 .y 0 32 = true := by
  decide +kernel

private theorem y_32 : checkChunk 10 .y 32 32 = true := by
  decide +kernel

private theorem y_64 : checkChunk 10 .y 64 32 = true := by
  decide +kernel

private theorem y_96 : checkChunk 10 .y 96 32 = true := by
  decide +kernel

private theorem y_128 : checkChunk 10 .y 128 32 = true := by
  decide +kernel

private theorem y_160 : checkChunk 10 .y 160 32 = true := by
  decide +kernel

private theorem y_192 : checkChunk 10 .y 192 32 = true := by
  decide +kernel

private theorem y_224 : checkChunk 10 .y 224 32 = true := by
  decide +kernel

private theorem y_256 : checkChunk 10 .y 256 32 = true := by
  decide +kernel

private theorem y_288 : checkChunk 10 .y 288 32 = true := by
  decide +kernel

private theorem y_320 : checkChunk 10 .y 320 32 = true := by
  decide +kernel

private theorem y_352 : checkChunk 10 .y 352 12 = true := by
  decide +kernel

private theorem bucket_y : checkChunk 10 .y 0 (replaySize 10 .y) = true := by
  rw [show replaySize 10 .y = 364 by decide +kernel]
  have h64 : checkChunk 10 .y 0 64 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 10 .y 0 32 32 y_0
        (by simpa only [Nat.zero_add] using y_32))
  have h96 : checkChunk 10 .y 0 96 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 10 .y 0 64 32 h64
        (by simpa only [Nat.zero_add] using y_64))
  have h128 : checkChunk 10 .y 0 128 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 10 .y 0 96 32 h96
        (by simpa only [Nat.zero_add] using y_96))
  have h160 : checkChunk 10 .y 0 160 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 10 .y 0 128 32 h128
        (by simpa only [Nat.zero_add] using y_128))
  have h192 : checkChunk 10 .y 0 192 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 10 .y 0 160 32 h160
        (by simpa only [Nat.zero_add] using y_160))
  have h224 : checkChunk 10 .y 0 224 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 10 .y 0 192 32 h192
        (by simpa only [Nat.zero_add] using y_192))
  have h256 : checkChunk 10 .y 0 256 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 10 .y 0 224 32 h224
        (by simpa only [Nat.zero_add] using y_224))
  have h288 : checkChunk 10 .y 0 288 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 10 .y 0 256 32 h256
        (by simpa only [Nat.zero_add] using y_256))
  have h320 : checkChunk 10 .y 0 320 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 10 .y 0 288 32 h288
        (by simpa only [Nat.zero_add] using y_288))
  have h352 : checkChunk 10 .y 0 352 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 10 .y 0 320 32 h320
        (by simpa only [Nat.zero_add] using y_320))
  have h364 : checkChunk 10 .y 0 364 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 10 .y 0 352 12 h352
        (by simpa only [Nat.zero_add] using y_352))
  exact h364

private theorem seed_0 : checkChunk 10 .seed 0 32 = true := by
  decide +kernel

private theorem seed_32 : checkChunk 10 .seed 32 32 = true := by
  decide +kernel

private theorem seed_64 : checkChunk 10 .seed 64 32 = true := by
  decide +kernel

private theorem seed_96 : checkChunk 10 .seed 96 32 = true := by
  decide +kernel

private theorem seed_128 : checkChunk 10 .seed 128 32 = true := by
  decide +kernel

private theorem seed_160 : checkChunk 10 .seed 160 26 = true := by
  decide +kernel

private theorem bucket_seed : checkChunk 10 .seed 0 (replaySize 10 .seed) = true := by
  rw [show replaySize 10 .seed = 186 by decide +kernel]
  have h64 : checkChunk 10 .seed 0 64 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 10 .seed 0 32 32 seed_0
        (by simpa only [Nat.zero_add] using seed_32))
  have h96 : checkChunk 10 .seed 0 96 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 10 .seed 0 64 32 h64
        (by simpa only [Nat.zero_add] using seed_64))
  have h128 : checkChunk 10 .seed 0 128 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 10 .seed 0 96 32 h96
        (by simpa only [Nat.zero_add] using seed_96))
  have h160 : checkChunk 10 .seed 0 160 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 10 .seed 0 128 32 h128
        (by simpa only [Nat.zero_add] using seed_128))
  have h186 : checkChunk 10 .seed 0 186 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 10 .seed 0 160 26 h160
        (by simpa only [Nat.zero_add] using seed_160))
  exact h186

private theorem q0_0 : checkChunk 10 .q0 0 32 = true := by
  decide +kernel

private theorem q0_32 : checkChunk 10 .q0 32 32 = true := by
  decide +kernel

private theorem q0_64 : checkChunk 10 .q0 64 32 = true := by
  decide +kernel

private theorem q0_96 : checkChunk 10 .q0 96 32 = true := by
  decide +kernel

private theorem q0_128 : checkChunk 10 .q0 128 12 = true := by
  decide +kernel

private theorem bucket_q0 : checkChunk 10 .q0 0 (replaySize 10 .q0) = true := by
  rw [show replaySize 10 .q0 = 140 by decide +kernel]
  have h64 : checkChunk 10 .q0 0 64 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 10 .q0 0 32 32 q0_0
        (by simpa only [Nat.zero_add] using q0_32))
  have h96 : checkChunk 10 .q0 0 96 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 10 .q0 0 64 32 h64
        (by simpa only [Nat.zero_add] using q0_64))
  have h128 : checkChunk 10 .q0 0 128 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 10 .q0 0 96 32 h96
        (by simpa only [Nat.zero_add] using q0_96))
  have h140 : checkChunk 10 .q0 0 140 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 10 .q0 0 128 12 h128
        (by simpa only [Nat.zero_add] using q0_128))
  exact h140

private theorem left_0 : checkChunk 10 .left 0 32 = true := by
  decide +kernel

private theorem left_32 : checkChunk 10 .left 32 32 = true := by
  decide +kernel

private theorem left_64 : checkChunk 10 .left 64 32 = true := by
  decide +kernel

private theorem left_96 : checkChunk 10 .left 96 32 = true := by
  decide +kernel

private theorem left_128 : checkChunk 10 .left 128 32 = true := by
  decide +kernel

private theorem left_160 : checkChunk 10 .left 160 32 = true := by
  decide +kernel

private theorem left_192 : checkChunk 10 .left 192 32 = true := by
  decide +kernel

private theorem left_224 : checkChunk 10 .left 224 23 = true := by
  decide +kernel

private theorem bucket_left : checkChunk 10 .left 0 (replaySize 10 .left) = true := by
  rw [show replaySize 10 .left = 247 by decide +kernel]
  have h64 : checkChunk 10 .left 0 64 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 10 .left 0 32 32 left_0
        (by simpa only [Nat.zero_add] using left_32))
  have h96 : checkChunk 10 .left 0 96 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 10 .left 0 64 32 h64
        (by simpa only [Nat.zero_add] using left_64))
  have h128 : checkChunk 10 .left 0 128 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 10 .left 0 96 32 h96
        (by simpa only [Nat.zero_add] using left_96))
  have h160 : checkChunk 10 .left 0 160 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 10 .left 0 128 32 h128
        (by simpa only [Nat.zero_add] using left_128))
  have h192 : checkChunk 10 .left 0 192 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 10 .left 0 160 32 h160
        (by simpa only [Nat.zero_add] using left_160))
  have h224 : checkChunk 10 .left 0 224 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 10 .left 0 192 32 h192
        (by simpa only [Nat.zero_add] using left_192))
  have h247 : checkChunk 10 .left 0 247 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 10 .left 0 224 23 h224
        (by simpa only [Nat.zero_add] using left_224))
  exact h247

private theorem right_0 : checkChunk 10 .right 0 32 = true := by
  decide +kernel

private theorem right_32 : checkChunk 10 .right 32 32 = true := by
  decide +kernel

private theorem right_64 : checkChunk 10 .right 64 32 = true := by
  decide +kernel

private theorem right_96 : checkChunk 10 .right 96 2 = true := by
  decide +kernel

private theorem bucket_right : checkChunk 10 .right 0 (replaySize 10 .right) = true := by
  rw [show replaySize 10 .right = 98 by decide +kernel]
  have h64 : checkChunk 10 .right 0 64 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 10 .right 0 32 32 right_0
        (by simpa only [Nat.zero_add] using right_32))
  have h96 : checkChunk 10 .right 0 96 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 10 .right 0 64 32 h64
        (by simpa only [Nat.zero_add] using right_64))
  have h98 : checkChunk 10 .right 0 98 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 10 .right 0 96 2 h96
        (by simpa only [Nat.zero_add] using right_96))
  exact h98

private theorem halt_0 : checkChunk 10 .halt 0 20 = true := by
  decide +kernel

private theorem bucket_halt : checkChunk 10 .halt 0 (replaySize 10 .halt) = true := by
  rw [show replaySize 10 .halt = 20 by decide +kernel]
  exact halt_0

private theorem cleanup_0 : checkChunk 10 .cleanup 0 32 = true := by
  decide +kernel

private theorem cleanup_32 : checkChunk 10 .cleanup 32 12 = true := by
  decide +kernel

private theorem bucket_cleanup : checkChunk 10 .cleanup 0 (replaySize 10 .cleanup) = true := by
  rw [show replaySize 10 .cleanup = 44 by decide +kernel]
  have h44 : checkChunk 10 .cleanup 0 44 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 10 .cleanup 0 32 12 cleanup_0
        (by simpa only [Nat.zero_add] using cleanup_32))
  exact h44

theorem concreteLayer10 :
    checkLayer 10 (concreteFrontier 10) (concreteFrontier 11)
      (concreteHints 10) = true := by
  apply checkLayer_of_chunks
  intro p
  cases p with
  | p => decide +kernel
  | x => exact bucket_x
  | y => exact bucket_y
  | seed => exact bucket_seed
  | q0 => exact bucket_q0
  | left => exact bucket_left
  | right => exact bucket_right
  | halt => exact bucket_halt
  | cleanup => exact bucket_cleanup

#print axioms concreteLayer10

end Q61IncHaltLossCertificate
