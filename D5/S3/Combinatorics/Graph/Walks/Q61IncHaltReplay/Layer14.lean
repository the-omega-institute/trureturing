/- GID: D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Layer14
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Layer14
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Combinatorics/Graph/Walks/Q61IncHaltExactValue.exact_horizons; premises=D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Layer14.concreteLayer14
   digest: Kernel replay of layer 14 of the guarded increment-halt certificate. -/
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay.Data

namespace Q61IncHaltLossCertificate

set_option Elab.async false
set_option maxRecDepth 4096

private theorem left_0 : checkChunk 14 .left 0 32 = true := by
  decide +kernel

private theorem left_32 : checkChunk 14 .left 32 32 = true := by
  decide +kernel

private theorem left_64 : checkChunk 14 .left 64 32 = true := by
  decide +kernel

private theorem left_96 : checkChunk 14 .left 96 32 = true := by
  decide +kernel

private theorem left_128 : checkChunk 14 .left 128 32 = true := by
  decide +kernel

private theorem left_160 : checkChunk 14 .left 160 32 = true := by
  decide +kernel

private theorem left_192 : checkChunk 14 .left 192 32 = true := by
  decide +kernel

private theorem left_224 : checkChunk 14 .left 224 32 = true := by
  decide +kernel

private theorem left_256 : checkChunk 14 .left 256 32 = true := by
  decide +kernel

private theorem left_288 : checkChunk 14 .left 288 32 = true := by
  decide +kernel

private theorem left_320 : checkChunk 14 .left 320 32 = true := by
  decide +kernel

private theorem left_352 : checkChunk 14 .left 352 32 = true := by
  decide +kernel

private theorem left_384 : checkChunk 14 .left 384 32 = true := by
  decide +kernel

private theorem left_416 : checkChunk 14 .left 416 32 = true := by
  decide +kernel

private theorem left_448 : checkChunk 14 .left 448 32 = true := by
  decide +kernel

private theorem left_480 : checkChunk 14 .left 480 32 = true := by
  decide +kernel

private theorem left_512 : checkChunk 14 .left 512 32 = true := by
  decide +kernel

private theorem left_544 : checkChunk 14 .left 544 32 = true := by
  decide +kernel

private theorem left_576 : checkChunk 14 .left 576 32 = true := by
  decide +kernel

private theorem left_608 : checkChunk 14 .left 608 32 = true := by
  decide +kernel

private theorem left_640 : checkChunk 14 .left 640 32 = true := by
  decide +kernel

private theorem left_672 : checkChunk 14 .left 672 32 = true := by
  decide +kernel

private theorem left_704 : checkChunk 14 .left 704 23 = true := by
  decide +kernel

private theorem bucket_left : checkChunk 14 .left 0 (replaySize 14 .left) = true := by
  rw [show replaySize 14 .left = 727 by decide +kernel]
  have h64 : checkChunk 14 .left 0 64 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 14 .left 0 32 32 left_0
        (by simpa only [Nat.zero_add] using left_32))
  have h96 : checkChunk 14 .left 0 96 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 14 .left 0 64 32 h64
        (by simpa only [Nat.zero_add] using left_64))
  have h128 : checkChunk 14 .left 0 128 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 14 .left 0 96 32 h96
        (by simpa only [Nat.zero_add] using left_96))
  have h160 : checkChunk 14 .left 0 160 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 14 .left 0 128 32 h128
        (by simpa only [Nat.zero_add] using left_128))
  have h192 : checkChunk 14 .left 0 192 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 14 .left 0 160 32 h160
        (by simpa only [Nat.zero_add] using left_160))
  have h224 : checkChunk 14 .left 0 224 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 14 .left 0 192 32 h192
        (by simpa only [Nat.zero_add] using left_192))
  have h256 : checkChunk 14 .left 0 256 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 14 .left 0 224 32 h224
        (by simpa only [Nat.zero_add] using left_224))
  have h288 : checkChunk 14 .left 0 288 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 14 .left 0 256 32 h256
        (by simpa only [Nat.zero_add] using left_256))
  have h320 : checkChunk 14 .left 0 320 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 14 .left 0 288 32 h288
        (by simpa only [Nat.zero_add] using left_288))
  have h352 : checkChunk 14 .left 0 352 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 14 .left 0 320 32 h320
        (by simpa only [Nat.zero_add] using left_320))
  have h384 : checkChunk 14 .left 0 384 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 14 .left 0 352 32 h352
        (by simpa only [Nat.zero_add] using left_352))
  have h416 : checkChunk 14 .left 0 416 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 14 .left 0 384 32 h384
        (by simpa only [Nat.zero_add] using left_384))
  have h448 : checkChunk 14 .left 0 448 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 14 .left 0 416 32 h416
        (by simpa only [Nat.zero_add] using left_416))
  have h480 : checkChunk 14 .left 0 480 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 14 .left 0 448 32 h448
        (by simpa only [Nat.zero_add] using left_448))
  have h512 : checkChunk 14 .left 0 512 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 14 .left 0 480 32 h480
        (by simpa only [Nat.zero_add] using left_480))
  have h544 : checkChunk 14 .left 0 544 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 14 .left 0 512 32 h512
        (by simpa only [Nat.zero_add] using left_512))
  have h576 : checkChunk 14 .left 0 576 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 14 .left 0 544 32 h544
        (by simpa only [Nat.zero_add] using left_544))
  have h608 : checkChunk 14 .left 0 608 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 14 .left 0 576 32 h576
        (by simpa only [Nat.zero_add] using left_576))
  have h640 : checkChunk 14 .left 0 640 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 14 .left 0 608 32 h608
        (by simpa only [Nat.zero_add] using left_608))
  have h672 : checkChunk 14 .left 0 672 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 14 .left 0 640 32 h640
        (by simpa only [Nat.zero_add] using left_640))
  have h704 : checkChunk 14 .left 0 704 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 14 .left 0 672 32 h672
        (by simpa only [Nat.zero_add] using left_672))
  have h727 : checkChunk 14 .left 0 727 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 14 .left 0 704 23 h704
        (by simpa only [Nat.zero_add] using left_704))
  exact h727

private theorem right_0 : checkChunk 14 .right 0 32 = true := by
  decide +kernel

private theorem right_32 : checkChunk 14 .right 32 32 = true := by
  decide +kernel

private theorem right_64 : checkChunk 14 .right 64 32 = true := by
  decide +kernel

private theorem right_96 : checkChunk 14 .right 96 32 = true := by
  decide +kernel

private theorem right_128 : checkChunk 14 .right 128 32 = true := by
  decide +kernel

private theorem right_160 : checkChunk 14 .right 160 32 = true := by
  decide +kernel

private theorem right_192 : checkChunk 14 .right 192 32 = true := by
  decide +kernel

private theorem right_224 : checkChunk 14 .right 224 32 = true := by
  decide +kernel

private theorem right_256 : checkChunk 14 .right 256 32 = true := by
  decide +kernel

private theorem right_288 : checkChunk 14 .right 288 32 = true := by
  decide +kernel

private theorem right_320 : checkChunk 14 .right 320 32 = true := by
  decide +kernel

private theorem right_352 : checkChunk 14 .right 352 20 = true := by
  decide +kernel

private theorem bucket_right : checkChunk 14 .right 0 (replaySize 14 .right) = true := by
  rw [show replaySize 14 .right = 372 by decide +kernel]
  have h64 : checkChunk 14 .right 0 64 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 14 .right 0 32 32 right_0
        (by simpa only [Nat.zero_add] using right_32))
  have h96 : checkChunk 14 .right 0 96 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 14 .right 0 64 32 h64
        (by simpa only [Nat.zero_add] using right_64))
  have h128 : checkChunk 14 .right 0 128 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 14 .right 0 96 32 h96
        (by simpa only [Nat.zero_add] using right_96))
  have h160 : checkChunk 14 .right 0 160 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 14 .right 0 128 32 h128
        (by simpa only [Nat.zero_add] using right_128))
  have h192 : checkChunk 14 .right 0 192 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 14 .right 0 160 32 h160
        (by simpa only [Nat.zero_add] using right_160))
  have h224 : checkChunk 14 .right 0 224 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 14 .right 0 192 32 h192
        (by simpa only [Nat.zero_add] using right_192))
  have h256 : checkChunk 14 .right 0 256 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 14 .right 0 224 32 h224
        (by simpa only [Nat.zero_add] using right_224))
  have h288 : checkChunk 14 .right 0 288 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 14 .right 0 256 32 h256
        (by simpa only [Nat.zero_add] using right_256))
  have h320 : checkChunk 14 .right 0 320 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 14 .right 0 288 32 h288
        (by simpa only [Nat.zero_add] using right_288))
  have h352 : checkChunk 14 .right 0 352 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 14 .right 0 320 32 h320
        (by simpa only [Nat.zero_add] using right_320))
  have h372 : checkChunk 14 .right 0 372 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 14 .right 0 352 20 h352
        (by simpa only [Nat.zero_add] using right_352))
  exact h372

private theorem halt_0 : checkChunk 14 .halt 0 32 = true := by
  decide +kernel

private theorem halt_32 : checkChunk 14 .halt 32 32 = true := by
  decide +kernel

private theorem halt_64 : checkChunk 14 .halt 64 8 = true := by
  decide +kernel

private theorem bucket_halt : checkChunk 14 .halt 0 (replaySize 14 .halt) = true := by
  rw [show replaySize 14 .halt = 72 by decide +kernel]
  have h64 : checkChunk 14 .halt 0 64 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 14 .halt 0 32 32 halt_0
        (by simpa only [Nat.zero_add] using halt_32))
  have h72 : checkChunk 14 .halt 0 72 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 14 .halt 0 64 8 h64
        (by simpa only [Nat.zero_add] using halt_64))
  exact h72

private theorem cleanup_0 : checkChunk 14 .cleanup 0 32 = true := by
  decide +kernel

private theorem cleanup_32 : checkChunk 14 .cleanup 32 32 = true := by
  decide +kernel

private theorem cleanup_64 : checkChunk 14 .cleanup 64 32 = true := by
  decide +kernel

private theorem cleanup_96 : checkChunk 14 .cleanup 96 32 = true := by
  decide +kernel

private theorem cleanup_128 : checkChunk 14 .cleanup 128 32 = true := by
  decide +kernel

private theorem cleanup_160 : checkChunk 14 .cleanup 160 26 = true := by
  decide +kernel

private theorem bucket_cleanup : checkChunk 14 .cleanup 0 (replaySize 14 .cleanup) = true := by
  rw [show replaySize 14 .cleanup = 186 by decide +kernel]
  have h64 : checkChunk 14 .cleanup 0 64 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 14 .cleanup 0 32 32 cleanup_0
        (by simpa only [Nat.zero_add] using cleanup_32))
  have h96 : checkChunk 14 .cleanup 0 96 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 14 .cleanup 0 64 32 h64
        (by simpa only [Nat.zero_add] using cleanup_64))
  have h128 : checkChunk 14 .cleanup 0 128 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 14 .cleanup 0 96 32 h96
        (by simpa only [Nat.zero_add] using cleanup_96))
  have h160 : checkChunk 14 .cleanup 0 160 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 14 .cleanup 0 128 32 h128
        (by simpa only [Nat.zero_add] using cleanup_128))
  have h186 : checkChunk 14 .cleanup 0 186 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 14 .cleanup 0 160 26 h160
        (by simpa only [Nat.zero_add] using cleanup_160))
  exact h186

theorem concreteLayer14 :
    checkLayer 14 (concreteFrontier 14) (concreteFrontier 15)
      (concreteHints 14) = true := by
  apply checkLayer_of_chunks
  intro p
  cases p with
  | p => decide +kernel
  | x => decide +kernel
  | y => decide +kernel
  | seed => decide +kernel
  | q0 => decide +kernel
  | left => exact bucket_left
  | right => exact bucket_right
  | halt => exact bucket_halt
  | cleanup => exact bucket_cleanup

#print axioms concreteLayer14

end Q61IncHaltLossCertificate
