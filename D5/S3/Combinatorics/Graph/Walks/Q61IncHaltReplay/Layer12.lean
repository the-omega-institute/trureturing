/- GID: D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Layer12
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Layer12
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Combinatorics/Graph/Walks/Q61IncHaltExactValue.exact_horizons; premises=D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Layer12.concreteLayer12
   digest: Kernel replay of layer 12 of the guarded increment-halt certificate. -/
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay.Data

namespace Q61IncHaltLossCertificate

set_option Elab.async false
set_option maxRecDepth 4096

private theorem seed_0 : checkChunk 12 .seed 0 32 = true := by
  decide +kernel

private theorem seed_32 : checkChunk 12 .seed 32 32 = true := by
  decide +kernel

private theorem seed_64 : checkChunk 12 .seed 64 32 = true := by
  decide +kernel

private theorem seed_96 : checkChunk 12 .seed 96 32 = true := by
  decide +kernel

private theorem seed_128 : checkChunk 12 .seed 128 32 = true := by
  decide +kernel

private theorem seed_160 : checkChunk 12 .seed 160 32 = true := by
  decide +kernel

private theorem seed_192 : checkChunk 12 .seed 192 32 = true := by
  decide +kernel

private theorem seed_224 : checkChunk 12 .seed 224 6 = true := by
  decide +kernel

private theorem bucket_seed : checkChunk 12 .seed 0 (replaySize 12 .seed) = true := by
  rw [show replaySize 12 .seed = 230 by decide +kernel]
  have h64 : checkChunk 12 .seed 0 64 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 12 .seed 0 32 32 seed_0
        (by simpa only [Nat.zero_add] using seed_32))
  have h96 : checkChunk 12 .seed 0 96 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 12 .seed 0 64 32 h64
        (by simpa only [Nat.zero_add] using seed_64))
  have h128 : checkChunk 12 .seed 0 128 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 12 .seed 0 96 32 h96
        (by simpa only [Nat.zero_add] using seed_96))
  have h160 : checkChunk 12 .seed 0 160 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 12 .seed 0 128 32 h128
        (by simpa only [Nat.zero_add] using seed_128))
  have h192 : checkChunk 12 .seed 0 192 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 12 .seed 0 160 32 h160
        (by simpa only [Nat.zero_add] using seed_160))
  have h224 : checkChunk 12 .seed 0 224 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 12 .seed 0 192 32 h192
        (by simpa only [Nat.zero_add] using seed_192))
  have h230 : checkChunk 12 .seed 0 230 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 12 .seed 0 224 6 h224
        (by simpa only [Nat.zero_add] using seed_224))
  exact h230

private theorem q0_0 : checkChunk 12 .q0 0 32 = true := by
  decide +kernel

private theorem q0_32 : checkChunk 12 .q0 32 32 = true := by
  decide +kernel

private theorem q0_64 : checkChunk 12 .q0 64 32 = true := by
  decide +kernel

private theorem q0_96 : checkChunk 12 .q0 96 32 = true := by
  decide +kernel

private theorem q0_128 : checkChunk 12 .q0 128 32 = true := by
  decide +kernel

private theorem q0_160 : checkChunk 12 .q0 160 32 = true := by
  decide +kernel

private theorem q0_192 : checkChunk 12 .q0 192 32 = true := by
  decide +kernel

private theorem q0_224 : checkChunk 12 .q0 224 12 = true := by
  decide +kernel

private theorem bucket_q0 : checkChunk 12 .q0 0 (replaySize 12 .q0) = true := by
  rw [show replaySize 12 .q0 = 236 by decide +kernel]
  have h64 : checkChunk 12 .q0 0 64 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 12 .q0 0 32 32 q0_0
        (by simpa only [Nat.zero_add] using q0_32))
  have h96 : checkChunk 12 .q0 0 96 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 12 .q0 0 64 32 h64
        (by simpa only [Nat.zero_add] using q0_64))
  have h128 : checkChunk 12 .q0 0 128 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 12 .q0 0 96 32 h96
        (by simpa only [Nat.zero_add] using q0_96))
  have h160 : checkChunk 12 .q0 0 160 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 12 .q0 0 128 32 h128
        (by simpa only [Nat.zero_add] using q0_128))
  have h192 : checkChunk 12 .q0 0 192 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 12 .q0 0 160 32 h160
        (by simpa only [Nat.zero_add] using q0_160))
  have h224 : checkChunk 12 .q0 0 224 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 12 .q0 0 192 32 h192
        (by simpa only [Nat.zero_add] using q0_192))
  have h236 : checkChunk 12 .q0 0 236 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 12 .q0 0 224 12 h224
        (by simpa only [Nat.zero_add] using q0_224))
  exact h236

private theorem left_0 : checkChunk 12 .left 0 32 = true := by
  decide +kernel

private theorem left_32 : checkChunk 12 .left 32 32 = true := by
  decide +kernel

private theorem left_64 : checkChunk 12 .left 64 32 = true := by
  decide +kernel

private theorem left_96 : checkChunk 12 .left 96 32 = true := by
  decide +kernel

private theorem left_128 : checkChunk 12 .left 128 32 = true := by
  decide +kernel

private theorem left_160 : checkChunk 12 .left 160 32 = true := by
  decide +kernel

private theorem left_192 : checkChunk 12 .left 192 32 = true := by
  decide +kernel

private theorem left_224 : checkChunk 12 .left 224 32 = true := by
  decide +kernel

private theorem left_256 : checkChunk 12 .left 256 32 = true := by
  decide +kernel

private theorem left_288 : checkChunk 12 .left 288 32 = true := by
  decide +kernel

private theorem left_320 : checkChunk 12 .left 320 32 = true := by
  decide +kernel

private theorem left_352 : checkChunk 12 .left 352 32 = true := by
  decide +kernel

private theorem left_384 : checkChunk 12 .left 384 32 = true := by
  decide +kernel

private theorem left_416 : checkChunk 12 .left 416 32 = true := by
  decide +kernel

private theorem left_448 : checkChunk 12 .left 448 32 = true := by
  decide +kernel

private theorem left_480 : checkChunk 12 .left 480 25 = true := by
  decide +kernel

private theorem bucket_left : checkChunk 12 .left 0 (replaySize 12 .left) = true := by
  rw [show replaySize 12 .left = 505 by decide +kernel]
  have h64 : checkChunk 12 .left 0 64 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 12 .left 0 32 32 left_0
        (by simpa only [Nat.zero_add] using left_32))
  have h96 : checkChunk 12 .left 0 96 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 12 .left 0 64 32 h64
        (by simpa only [Nat.zero_add] using left_64))
  have h128 : checkChunk 12 .left 0 128 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 12 .left 0 96 32 h96
        (by simpa only [Nat.zero_add] using left_96))
  have h160 : checkChunk 12 .left 0 160 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 12 .left 0 128 32 h128
        (by simpa only [Nat.zero_add] using left_128))
  have h192 : checkChunk 12 .left 0 192 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 12 .left 0 160 32 h160
        (by simpa only [Nat.zero_add] using left_160))
  have h224 : checkChunk 12 .left 0 224 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 12 .left 0 192 32 h192
        (by simpa only [Nat.zero_add] using left_192))
  have h256 : checkChunk 12 .left 0 256 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 12 .left 0 224 32 h224
        (by simpa only [Nat.zero_add] using left_224))
  have h288 : checkChunk 12 .left 0 288 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 12 .left 0 256 32 h256
        (by simpa only [Nat.zero_add] using left_256))
  have h320 : checkChunk 12 .left 0 320 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 12 .left 0 288 32 h288
        (by simpa only [Nat.zero_add] using left_288))
  have h352 : checkChunk 12 .left 0 352 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 12 .left 0 320 32 h320
        (by simpa only [Nat.zero_add] using left_320))
  have h384 : checkChunk 12 .left 0 384 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 12 .left 0 352 32 h352
        (by simpa only [Nat.zero_add] using left_352))
  have h416 : checkChunk 12 .left 0 416 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 12 .left 0 384 32 h384
        (by simpa only [Nat.zero_add] using left_384))
  have h448 : checkChunk 12 .left 0 448 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 12 .left 0 416 32 h416
        (by simpa only [Nat.zero_add] using left_416))
  have h480 : checkChunk 12 .left 0 480 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 12 .left 0 448 32 h448
        (by simpa only [Nat.zero_add] using left_448))
  have h505 : checkChunk 12 .left 0 505 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 12 .left 0 480 25 h480
        (by simpa only [Nat.zero_add] using left_480))
  exact h505

private theorem right_0 : checkChunk 12 .right 0 32 = true := by
  decide +kernel

private theorem right_32 : checkChunk 12 .right 32 32 = true := by
  decide +kernel

private theorem right_64 : checkChunk 12 .right 64 32 = true := by
  decide +kernel

private theorem right_96 : checkChunk 12 .right 96 32 = true := by
  decide +kernel

private theorem right_128 : checkChunk 12 .right 128 32 = true := by
  decide +kernel

private theorem right_160 : checkChunk 12 .right 160 32 = true := by
  decide +kernel

private theorem right_192 : checkChunk 12 .right 192 14 = true := by
  decide +kernel

private theorem bucket_right : checkChunk 12 .right 0 (replaySize 12 .right) = true := by
  rw [show replaySize 12 .right = 206 by decide +kernel]
  have h64 : checkChunk 12 .right 0 64 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 12 .right 0 32 32 right_0
        (by simpa only [Nat.zero_add] using right_32))
  have h96 : checkChunk 12 .right 0 96 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 12 .right 0 64 32 h64
        (by simpa only [Nat.zero_add] using right_64))
  have h128 : checkChunk 12 .right 0 128 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 12 .right 0 96 32 h96
        (by simpa only [Nat.zero_add] using right_96))
  have h160 : checkChunk 12 .right 0 160 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 12 .right 0 128 32 h128
        (by simpa only [Nat.zero_add] using right_128))
  have h192 : checkChunk 12 .right 0 192 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 12 .right 0 160 32 h160
        (by simpa only [Nat.zero_add] using right_160))
  have h206 : checkChunk 12 .right 0 206 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 12 .right 0 192 14 h192
        (by simpa only [Nat.zero_add] using right_192))
  exact h206

private theorem halt_0 : checkChunk 12 .halt 0 32 = true := by
  decide +kernel

private theorem halt_32 : checkChunk 12 .halt 32 12 = true := by
  decide +kernel

private theorem bucket_halt : checkChunk 12 .halt 0 (replaySize 12 .halt) = true := by
  rw [show replaySize 12 .halt = 44 by decide +kernel]
  have h44 : checkChunk 12 .halt 0 44 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 12 .halt 0 32 12 halt_0
        (by simpa only [Nat.zero_add] using halt_32))
  exact h44

private theorem cleanup_0 : checkChunk 12 .cleanup 0 32 = true := by
  decide +kernel

private theorem cleanup_32 : checkChunk 12 .cleanup 32 32 = true := by
  decide +kernel

private theorem cleanup_64 : checkChunk 12 .cleanup 64 24 = true := by
  decide +kernel

private theorem bucket_cleanup : checkChunk 12 .cleanup 0 (replaySize 12 .cleanup) = true := by
  rw [show replaySize 12 .cleanup = 88 by decide +kernel]
  have h64 : checkChunk 12 .cleanup 0 64 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 12 .cleanup 0 32 32 cleanup_0
        (by simpa only [Nat.zero_add] using cleanup_32))
  have h88 : checkChunk 12 .cleanup 0 88 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 12 .cleanup 0 64 24 h64
        (by simpa only [Nat.zero_add] using cleanup_64))
  exact h88

theorem concreteLayer12 :
    checkLayer 12 (concreteFrontier 12) (concreteFrontier 13)
      (concreteHints 12) = true := by
  apply checkLayer_of_chunks
  intro p
  cases p with
  | p => decide +kernel
  | x => decide +kernel
  | y => decide +kernel
  | seed => exact bucket_seed
  | q0 => exact bucket_q0
  | left => exact bucket_left
  | right => exact bucket_right
  | halt => exact bucket_halt
  | cleanup => exact bucket_cleanup

#print axioms concreteLayer12

end Q61IncHaltLossCertificate
