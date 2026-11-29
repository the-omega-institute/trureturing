/- GID: D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Layer15
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Layer15
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Combinatorics/Graph/Walks/Q61IncHaltExactValue.exact_horizons; premises=D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Layer15.concreteLayer15
   digest: Kernel replay of layer 15 of the guarded increment-halt certificate. -/
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay.Data

namespace Q61IncHaltLossCertificate

set_option Elab.async false
set_option maxRecDepth 4096

private theorem right_0 : checkChunk 15 .right 0 32 = true := by
  decide +kernel

private theorem right_32 : checkChunk 15 .right 32 32 = true := by
  decide +kernel

private theorem right_64 : checkChunk 15 .right 64 32 = true := by
  decide +kernel

private theorem right_96 : checkChunk 15 .right 96 32 = true := by
  decide +kernel

private theorem right_128 : checkChunk 15 .right 128 32 = true := by
  decide +kernel

private theorem right_160 : checkChunk 15 .right 160 32 = true := by
  decide +kernel

private theorem right_192 : checkChunk 15 .right 192 32 = true := by
  decide +kernel

private theorem right_224 : checkChunk 15 .right 224 32 = true := by
  decide +kernel

private theorem right_256 : checkChunk 15 .right 256 32 = true := by
  decide +kernel

private theorem right_288 : checkChunk 15 .right 288 32 = true := by
  decide +kernel

private theorem right_320 : checkChunk 15 .right 320 12 = true := by
  decide +kernel

private theorem bucket_right : checkChunk 15 .right 0 (replaySize 15 .right) = true := by
  rw [show replaySize 15 .right = 332 by decide +kernel]
  have h64 : checkChunk 15 .right 0 64 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 15 .right 0 32 32 right_0
        (by simpa only [Nat.zero_add] using right_32))
  have h96 : checkChunk 15 .right 0 96 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 15 .right 0 64 32 h64
        (by simpa only [Nat.zero_add] using right_64))
  have h128 : checkChunk 15 .right 0 128 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 15 .right 0 96 32 h96
        (by simpa only [Nat.zero_add] using right_96))
  have h160 : checkChunk 15 .right 0 160 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 15 .right 0 128 32 h128
        (by simpa only [Nat.zero_add] using right_128))
  have h192 : checkChunk 15 .right 0 192 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 15 .right 0 160 32 h160
        (by simpa only [Nat.zero_add] using right_160))
  have h224 : checkChunk 15 .right 0 224 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 15 .right 0 192 32 h192
        (by simpa only [Nat.zero_add] using right_192))
  have h256 : checkChunk 15 .right 0 256 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 15 .right 0 224 32 h224
        (by simpa only [Nat.zero_add] using right_224))
  have h288 : checkChunk 15 .right 0 288 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 15 .right 0 256 32 h256
        (by simpa only [Nat.zero_add] using right_256))
  have h320 : checkChunk 15 .right 0 320 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 15 .right 0 288 32 h288
        (by simpa only [Nat.zero_add] using right_288))
  have h332 : checkChunk 15 .right 0 332 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 15 .right 0 320 12 h320
        (by simpa only [Nat.zero_add] using right_320))
  exact h332

private theorem halt_0 : checkChunk 15 .halt 0 32 = true := by
  decide +kernel

private theorem halt_32 : checkChunk 15 .halt 32 32 = true := by
  decide +kernel

private theorem halt_64 : checkChunk 15 .halt 64 16 = true := by
  decide +kernel

private theorem bucket_halt : checkChunk 15 .halt 0 (replaySize 15 .halt) = true := by
  rw [show replaySize 15 .halt = 80 by decide +kernel]
  have h64 : checkChunk 15 .halt 0 64 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 15 .halt 0 32 32 halt_0
        (by simpa only [Nat.zero_add] using halt_32))
  have h80 : checkChunk 15 .halt 0 80 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 15 .halt 0 64 16 h64
        (by simpa only [Nat.zero_add] using halt_64))
  exact h80

private theorem cleanup_0 : checkChunk 15 .cleanup 0 32 = true := by
  decide +kernel

private theorem cleanup_32 : checkChunk 15 .cleanup 32 32 = true := by
  decide +kernel

private theorem cleanup_64 : checkChunk 15 .cleanup 64 32 = true := by
  decide +kernel

private theorem cleanup_96 : checkChunk 15 .cleanup 96 32 = true := by
  decide +kernel

private theorem cleanup_128 : checkChunk 15 .cleanup 128 32 = true := by
  decide +kernel

private theorem cleanup_160 : checkChunk 15 .cleanup 160 32 = true := by
  decide +kernel

private theorem cleanup_192 : checkChunk 15 .cleanup 192 32 = true := by
  decide +kernel

private theorem cleanup_224 : checkChunk 15 .cleanup 224 32 = true := by
  decide +kernel

private theorem cleanup_256 : checkChunk 15 .cleanup 256 4 = true := by
  decide +kernel

private theorem bucket_cleanup : checkChunk 15 .cleanup 0 (replaySize 15 .cleanup) = true := by
  rw [show replaySize 15 .cleanup = 260 by decide +kernel]
  have h64 : checkChunk 15 .cleanup 0 64 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 15 .cleanup 0 32 32 cleanup_0
        (by simpa only [Nat.zero_add] using cleanup_32))
  have h96 : checkChunk 15 .cleanup 0 96 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 15 .cleanup 0 64 32 h64
        (by simpa only [Nat.zero_add] using cleanup_64))
  have h128 : checkChunk 15 .cleanup 0 128 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 15 .cleanup 0 96 32 h96
        (by simpa only [Nat.zero_add] using cleanup_96))
  have h160 : checkChunk 15 .cleanup 0 160 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 15 .cleanup 0 128 32 h128
        (by simpa only [Nat.zero_add] using cleanup_128))
  have h192 : checkChunk 15 .cleanup 0 192 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 15 .cleanup 0 160 32 h160
        (by simpa only [Nat.zero_add] using cleanup_160))
  have h224 : checkChunk 15 .cleanup 0 224 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 15 .cleanup 0 192 32 h192
        (by simpa only [Nat.zero_add] using cleanup_192))
  have h256 : checkChunk 15 .cleanup 0 256 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 15 .cleanup 0 224 32 h224
        (by simpa only [Nat.zero_add] using cleanup_224))
  have h260 : checkChunk 15 .cleanup 0 260 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 15 .cleanup 0 256 4 h256
        (by simpa only [Nat.zero_add] using cleanup_256))
  exact h260

theorem concreteLayer15 :
    checkLayer 15 (concreteFrontier 15) (concreteFrontier 16)
      (concreteHints 15) = true := by
  apply checkLayer_of_chunks
  intro p
  cases p with
  | p => decide +kernel
  | x => decide +kernel
  | y => decide +kernel
  | seed => decide +kernel
  | q0 => decide +kernel
  | left => decide +kernel
  | right => exact bucket_right
  | halt => exact bucket_halt
  | cleanup => exact bucket_cleanup

#print axioms concreteLayer15

end Q61IncHaltLossCertificate
