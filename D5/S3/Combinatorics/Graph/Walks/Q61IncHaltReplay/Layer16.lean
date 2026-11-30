/- GID: D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Layer16
   generality: I
   mirror-B: D5/B/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Layer16
   mirror-E: none(waiver:evidence-not-specified-by-formal-manifest)
   anchors: []
   utility: kind=numeric-reduction; basis=consumer=D5/S3/Combinatorics/Graph/Walks/Q61IncHaltExactValue.exact_horizons; premises=D5/S3/Combinatorics/Graph/Walks/Q61IncHaltReplay/Layer16.concreteLayer16
   digest: Kernel replay of layer 16 of the guarded increment-halt certificate. -/
import D5.S3.Combinatorics.Graph.Walks.Q61IncHaltReplay.Data

namespace Q61IncHaltLossCertificate

set_option Elab.async false
set_option maxRecDepth 4096

private theorem halt_0 : checkChunk 16 .halt 0 32 = true := by
  decide +kernel

private theorem halt_32 : checkChunk 16 .halt 32 30 = true := by
  decide +kernel

private theorem bucket_halt : checkChunk 16 .halt 0 (replaySize 16 .halt) = true := by
  rw [show replaySize 16 .halt = 62 by decide +kernel]
  have h62 : checkChunk 16 .halt 0 62 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 16 .halt 0 32 30 halt_0
        (by simpa only [Nat.zero_add] using halt_32))
  exact h62

private theorem cleanup_0 : checkChunk 16 .cleanup 0 32 = true := by
  decide +kernel

private theorem cleanup_32 : checkChunk 16 .cleanup 32 32 = true := by
  decide +kernel

private theorem cleanup_64 : checkChunk 16 .cleanup 64 32 = true := by
  decide +kernel

private theorem cleanup_96 : checkChunk 16 .cleanup 96 32 = true := by
  decide +kernel

private theorem cleanup_128 : checkChunk 16 .cleanup 128 32 = true := by
  decide +kernel

private theorem cleanup_160 : checkChunk 16 .cleanup 160 32 = true := by
  decide +kernel

private theorem cleanup_192 : checkChunk 16 .cleanup 192 32 = true := by
  decide +kernel

private theorem cleanup_224 : checkChunk 16 .cleanup 224 32 = true := by
  decide +kernel

private theorem cleanup_256 : checkChunk 16 .cleanup 256 32 = true := by
  decide +kernel

private theorem cleanup_288 : checkChunk 16 .cleanup 288 32 = true := by
  decide +kernel

private theorem cleanup_320 : checkChunk 16 .cleanup 320 18 = true := by
  decide +kernel

private theorem bucket_cleanup : checkChunk 16 .cleanup 0 (replaySize 16 .cleanup) = true := by
  rw [show replaySize 16 .cleanup = 338 by decide +kernel]
  have h64 : checkChunk 16 .cleanup 0 64 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 16 .cleanup 0 32 32 cleanup_0
        (by simpa only [Nat.zero_add] using cleanup_32))
  have h96 : checkChunk 16 .cleanup 0 96 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 16 .cleanup 0 64 32 h64
        (by simpa only [Nat.zero_add] using cleanup_64))
  have h128 : checkChunk 16 .cleanup 0 128 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 16 .cleanup 0 96 32 h96
        (by simpa only [Nat.zero_add] using cleanup_96))
  have h160 : checkChunk 16 .cleanup 0 160 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 16 .cleanup 0 128 32 h128
        (by simpa only [Nat.zero_add] using cleanup_128))
  have h192 : checkChunk 16 .cleanup 0 192 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 16 .cleanup 0 160 32 h160
        (by simpa only [Nat.zero_add] using cleanup_160))
  have h224 : checkChunk 16 .cleanup 0 224 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 16 .cleanup 0 192 32 h192
        (by simpa only [Nat.zero_add] using cleanup_192))
  have h256 : checkChunk 16 .cleanup 0 256 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 16 .cleanup 0 224 32 h224
        (by simpa only [Nat.zero_add] using cleanup_224))
  have h288 : checkChunk 16 .cleanup 0 288 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 16 .cleanup 0 256 32 h256
        (by simpa only [Nat.zero_add] using cleanup_256))
  have h320 : checkChunk 16 .cleanup 0 320 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 16 .cleanup 0 288 32 h288
        (by simpa only [Nat.zero_add] using cleanup_288))
  have h338 : checkChunk 16 .cleanup 0 338 = true := by
    simpa only [Nat.reduceAdd] using
      (@checkChunk_join 16 .cleanup 0 320 18 h320
        (by simpa only [Nat.zero_add] using cleanup_320))
  exact h338

theorem concreteLayer16 :
    checkLayer 16 (concreteFrontier 16) (concreteFrontier 17)
      (concreteHints 16) = true := by
  apply checkLayer_of_chunks
  intro p
  cases p with
  | p => decide +kernel
  | x => decide +kernel
  | y => decide +kernel
  | seed => decide +kernel
  | q0 => decide +kernel
  | left => decide +kernel
  | right => decide +kernel
  | halt => exact bucket_halt
  | cleanup => exact bucket_cleanup

#print axioms concreteLayer16

end Q61IncHaltLossCertificate
