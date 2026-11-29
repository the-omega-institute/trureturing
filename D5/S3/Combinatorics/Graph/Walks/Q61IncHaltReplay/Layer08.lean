/- GID: D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Layer08
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Layer08
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Combinatorics/Graph/Walks/Q61IncHaltExactValue.exact_horizons; premises=D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Layer08.concreteLayer8
   digest: Kernel replay of layer 8 of the guarded increment-halt certificate. -/
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay.Data

namespace Q61IncHaltLossCertificate

set_option Elab.async false
set_option maxRecDepth 4096

private theorem p_0 : checkChunk 8 .p 0 32 = true := by
  decide +kernel

private theorem p_32 : checkChunk 8 .p 32 32 = true := by
  decide +kernel

private theorem p_64 : checkChunk 8 .p 64 32 = true := by
  decide +kernel

private theorem p_96 : checkChunk 8 .p 96 9 = true := by
  decide +kernel

private theorem bucket_p : checkChunk 8 .p 0 (replaySize 8 .p) = true := by
  rw [show replaySize 8 .p = 105 by decide +kernel]
  have h64 : checkChunk 8 .p 0 64 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 8 .p 0 32 32 p_0
        (by simpa only [Nat.zero_add] using p_32))
  have h96 : checkChunk 8 .p 0 96 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 8 .p 0 64 32 h64
        (by simpa only [Nat.zero_add] using p_64))
  have h105 : checkChunk 8 .p 0 105 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 8 .p 0 96 9 h96
        (by simpa only [Nat.zero_add] using p_96))
  exact h105

private theorem x_0 : checkChunk 8 .x 0 32 = true := by
  decide +kernel

private theorem x_32 : checkChunk 8 .x 32 32 = true := by
  decide +kernel

private theorem x_64 : checkChunk 8 .x 64 32 = true := by
  decide +kernel

private theorem x_96 : checkChunk 8 .x 96 32 = true := by
  decide +kernel

private theorem x_128 : checkChunk 8 .x 128 32 = true := by
  decide +kernel

private theorem x_160 : checkChunk 8 .x 160 32 = true := by
  decide +kernel

private theorem x_192 : checkChunk 8 .x 192 32 = true := by
  decide +kernel

private theorem x_224 : checkChunk 8 .x 224 32 = true := by
  decide +kernel

private theorem x_256 : checkChunk 8 .x 256 32 = true := by
  decide +kernel

private theorem x_288 : checkChunk 8 .x 288 32 = true := by
  decide +kernel

private theorem x_320 : checkChunk 8 .x 320 32 = true := by
  decide +kernel

private theorem x_352 : checkChunk 8 .x 352 32 = true := by
  decide +kernel

private theorem x_384 : checkChunk 8 .x 384 25 = true := by
  decide +kernel

private theorem bucket_x : checkChunk 8 .x 0 (replaySize 8 .x) = true := by
  rw [show replaySize 8 .x = 409 by decide +kernel]
  have h64 : checkChunk 8 .x 0 64 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 8 .x 0 32 32 x_0
        (by simpa only [Nat.zero_add] using x_32))
  have h96 : checkChunk 8 .x 0 96 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 8 .x 0 64 32 h64
        (by simpa only [Nat.zero_add] using x_64))
  have h128 : checkChunk 8 .x 0 128 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 8 .x 0 96 32 h96
        (by simpa only [Nat.zero_add] using x_96))
  have h160 : checkChunk 8 .x 0 160 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 8 .x 0 128 32 h128
        (by simpa only [Nat.zero_add] using x_128))
  have h192 : checkChunk 8 .x 0 192 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 8 .x 0 160 32 h160
        (by simpa only [Nat.zero_add] using x_160))
  have h224 : checkChunk 8 .x 0 224 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 8 .x 0 192 32 h192
        (by simpa only [Nat.zero_add] using x_192))
  have h256 : checkChunk 8 .x 0 256 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 8 .x 0 224 32 h224
        (by simpa only [Nat.zero_add] using x_224))
  have h288 : checkChunk 8 .x 0 288 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 8 .x 0 256 32 h256
        (by simpa only [Nat.zero_add] using x_256))
  have h320 : checkChunk 8 .x 0 320 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 8 .x 0 288 32 h288
        (by simpa only [Nat.zero_add] using x_288))
  have h352 : checkChunk 8 .x 0 352 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 8 .x 0 320 32 h320
        (by simpa only [Nat.zero_add] using x_320))
  have h384 : checkChunk 8 .x 0 384 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 8 .x 0 352 32 h352
        (by simpa only [Nat.zero_add] using x_352))
  have h409 : checkChunk 8 .x 0 409 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 8 .x 0 384 25 h384
        (by simpa only [Nat.zero_add] using x_384))
  exact h409

private theorem y_0 : checkChunk 8 .y 0 32 = true := by
  decide +kernel

private theorem y_32 : checkChunk 8 .y 32 32 = true := by
  decide +kernel

private theorem y_64 : checkChunk 8 .y 64 32 = true := by
  decide +kernel

private theorem y_96 : checkChunk 8 .y 96 32 = true := by
  decide +kernel

private theorem y_128 : checkChunk 8 .y 128 32 = true := by
  decide +kernel

private theorem y_160 : checkChunk 8 .y 160 32 = true := by
  decide +kernel

private theorem y_192 : checkChunk 8 .y 192 27 = true := by
  decide +kernel

private theorem bucket_y : checkChunk 8 .y 0 (replaySize 8 .y) = true := by
  rw [show replaySize 8 .y = 219 by decide +kernel]
  have h64 : checkChunk 8 .y 0 64 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 8 .y 0 32 32 y_0
        (by simpa only [Nat.zero_add] using y_32))
  have h96 : checkChunk 8 .y 0 96 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 8 .y 0 64 32 h64
        (by simpa only [Nat.zero_add] using y_64))
  have h128 : checkChunk 8 .y 0 128 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 8 .y 0 96 32 h96
        (by simpa only [Nat.zero_add] using y_96))
  have h160 : checkChunk 8 .y 0 160 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 8 .y 0 128 32 h128
        (by simpa only [Nat.zero_add] using y_128))
  have h192 : checkChunk 8 .y 0 192 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 8 .y 0 160 32 h160
        (by simpa only [Nat.zero_add] using y_160))
  have h219 : checkChunk 8 .y 0 219 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 8 .y 0 192 27 h192
        (by simpa only [Nat.zero_add] using y_192))
  exact h219

private theorem seed_0 : checkChunk 8 .seed 0 32 = true := by
  decide +kernel

private theorem seed_32 : checkChunk 8 .seed 32 32 = true := by
  decide +kernel

private theorem seed_64 : checkChunk 8 .seed 64 32 = true := by
  decide +kernel

private theorem seed_96 : checkChunk 8 .seed 96 4 = true := by
  decide +kernel

private theorem bucket_seed : checkChunk 8 .seed 0 (replaySize 8 .seed) = true := by
  rw [show replaySize 8 .seed = 100 by decide +kernel]
  have h64 : checkChunk 8 .seed 0 64 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 8 .seed 0 32 32 seed_0
        (by simpa only [Nat.zero_add] using seed_32))
  have h96 : checkChunk 8 .seed 0 96 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 8 .seed 0 64 32 h64
        (by simpa only [Nat.zero_add] using seed_64))
  have h100 : checkChunk 8 .seed 0 100 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 8 .seed 0 96 4 h96
        (by simpa only [Nat.zero_add] using seed_96))
  exact h100

private theorem q0_0 : checkChunk 8 .q0 0 32 = true := by
  decide +kernel

private theorem q0_32 : checkChunk 8 .q0 32 32 = true := by
  decide +kernel

private theorem q0_64 : checkChunk 8 .q0 64 32 = true := by
  decide +kernel

private theorem q0_96 : checkChunk 8 .q0 96 6 = true := by
  decide +kernel

private theorem bucket_q0 : checkChunk 8 .q0 0 (replaySize 8 .q0) = true := by
  rw [show replaySize 8 .q0 = 102 by decide +kernel]
  have h64 : checkChunk 8 .q0 0 64 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 8 .q0 0 32 32 q0_0
        (by simpa only [Nat.zero_add] using q0_32))
  have h96 : checkChunk 8 .q0 0 96 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 8 .q0 0 64 32 h64
        (by simpa only [Nat.zero_add] using q0_64))
  have h102 : checkChunk 8 .q0 0 102 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 8 .q0 0 96 6 h96
        (by simpa only [Nat.zero_add] using q0_96))
  exact h102

private theorem left_0 : checkChunk 8 .left 0 32 = true := by
  decide +kernel

private theorem left_32 : checkChunk 8 .left 32 32 = true := by
  decide +kernel

private theorem left_64 : checkChunk 8 .left 64 32 = true := by
  decide +kernel

private theorem left_96 : checkChunk 8 .left 96 17 = true := by
  decide +kernel

private theorem bucket_left : checkChunk 8 .left 0 (replaySize 8 .left) = true := by
  rw [show replaySize 8 .left = 113 by decide +kernel]
  have h64 : checkChunk 8 .left 0 64 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 8 .left 0 32 32 left_0
        (by simpa only [Nat.zero_add] using left_32))
  have h96 : checkChunk 8 .left 0 96 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 8 .left 0 64 32 h64
        (by simpa only [Nat.zero_add] using left_64))
  have h113 : checkChunk 8 .left 0 113 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 8 .left 0 96 17 h96
        (by simpa only [Nat.zero_add] using left_96))
  exact h113

private theorem right_0 : checkChunk 8 .right 0 32 = true := by
  decide +kernel

private theorem right_32 : checkChunk 8 .right 32 1 = true := by
  decide +kernel

private theorem bucket_right : checkChunk 8 .right 0 (replaySize 8 .right) = true := by
  rw [show replaySize 8 .right = 33 by decide +kernel]
  have h33 : checkChunk 8 .right 0 33 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 8 .right 0 32 1 right_0
        (by simpa only [Nat.zero_add] using right_32))
  exact h33

private theorem halt_0 : checkChunk 8 .halt 0 16 = true := by
  decide +kernel

private theorem bucket_halt : checkChunk 8 .halt 0 (replaySize 8 .halt) = true := by
  rw [show replaySize 8 .halt = 16 by decide +kernel]
  exact halt_0

private theorem cleanup_0 : checkChunk 8 .cleanup 0 12 = true := by
  decide +kernel

private theorem bucket_cleanup : checkChunk 8 .cleanup 0 (replaySize 8 .cleanup) = true := by
  rw [show replaySize 8 .cleanup = 12 by decide +kernel]
  exact cleanup_0

theorem concreteLayer8 :
    checkLayer 8 (concreteFrontier 8) (concreteFrontier 9)
      (concreteHints 8) = true := by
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

#print axioms concreteLayer8

end Q61IncHaltLossCertificate
