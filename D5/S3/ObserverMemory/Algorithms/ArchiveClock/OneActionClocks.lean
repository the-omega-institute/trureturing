/- GID: D5/S3/ObserverMemory/Algorithms/ArchiveClock/OneActionClocks
   generality: G
   mirror-B: D5/B/S3/ObserverMemory/Algorithms/ArchiveClock/OneActionClocks
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: For an archive clock with one action, readings compared by equality, n states and k allowed starts, archives up to length n - k + 1 decide exact recovery, and this length is attained. -/

module
prelude
public import OmegaMath.Computability.ArchiveClockOneActionReadings
public import OmegaMath.Computability.ArchiveClockOneActionStarts

/-! Archive clocks with a single action.

A step either is illegal or returns the next state and a reading, and it has an integer cost. An
archive lists actions with their readings. It is ambiguous when it replays from two allowed starts
with different costs. With one action an archive of length `L` is the list of `L` readings along one
orbit, so `n` states need far shorter archives than with several actions.

`HasArchiveDecoderThrough … h 0` says that one function of the archive returns the cost of every
successful replay of an archive of length at most `h` from an allowed start. `oneActionStep move`
is the clock with one action that is legal everywhere, moves by `move` and has a constant reading.

The theorems apply proofs from `Omega.Computability` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.ObserverMemory.Algorithms.ArchiveClock.OneActionClocks

open Omega
open Omega.Computability
open Omega.Computability.ArchivePeriod (matchesUnit oneActionCost oneActionStep)

universe u v w

variable {State : Type u} {Action : Type v} {Reading : Type w}

/-- Two given states disagree early. Let a clock have at most one action, which may be illegal in
some states, and let `states` list all states. If two states replay some archive with different
costs, the same two states do so for an archive of length at most `n - 1`, for the length `n` of
`states`. Nothing is assumed about the comparison of readings. -/
theorem given_starts_disagree_early
    (step : State → Action → Omega.Option (Omega.PProd State Reading))
    (cost : State → Action → Omega.Int) (sameReading : Reading → Reading → Omega.Bool)
    (single : ∀ a b : Action, Omega.Eq a b) (states : Omega.List State)
    (statesComplete : ∀ x,
      Omega.Exists (fun i => Omega.Eq (archiveStartAt states i) (Omega.Option.some x)))
    {x y : State} {h : Omega.Nat}
    (ambiguous : replayAmbiguityWithin step cost sameReading x y h) :
    replayAmbiguityWithin step cost sameReading x y states.length.pred :=
  one_action_ambiguity_within step cost sameReading single states statesComplete ambiguous

/-- Exact recovery with one action is decided by archives of length at most `n - k + 1`. Let a clock
have at most one action, let the comparison of readings decide equality, let `states` list all
states and let `chosen` list different allowed starts, each once. An exact decoder exists exactly
when one function of the archive is correct on all archives of length at most `n - k + 1`, for the
lengths `n` of `states` and `k` of `chosen`. If some archive is ambiguous, one of length at most
`n - k + 1` is. -/
theorem decoder_iff_through_start_cutoff
    (step : State → Action → Omega.Option (Omega.PProd State Reading))
    (cost : State → Action → Omega.Int) (sameReading : Reading → Reading → Omega.Bool)
    (single : ∀ a b : Action, Omega.Eq a b)
    (readingSound : ∀ a b, Omega.Iff (Omega.Eq (sameReading a b) Omega.Bool.true) (Omega.Eq a b))
    (starts chosen states : Omega.List State)
    (statesComplete : ∀ x,
      Omega.Exists (fun i => Omega.Eq (archiveStartAt states i) (Omega.Option.some x)))
    (chosenAllowed : ∀ i x, Omega.Eq (archiveStartAt chosen i) (Omega.Option.some x) →
      Omega.Exists (fun j => Omega.Eq (archiveStartAt starts j) (Omega.Option.some x)))
    (chosenOnce : ∀ i j x, Omega.Eq (archiveStartAt chosen i) (Omega.Option.some x) →
      Omega.Eq (archiveStartAt chosen j) (Omega.Option.some x) → Omega.Eq i j) :
    Omega.And
      (Omega.Iff (HasExactArchiveDecoder step cost sameReading starts)
        (HasArchiveDecoderThrough step cost sameReading starts
          (states.length.sub chosen.length).succ Omega.Nat.zero))
      (∀ h, allowedReplayAmbiguityWithin step cost sameReading
          (fun x => Omega.Exists (fun i =>
            Omega.Eq (archiveStartAt starts i) (Omega.Option.some x))) h →
        allowedReplayAmbiguityWithin step cost sameReading
          (fun x => Omega.Exists (fun i =>
            Omega.Eq (archiveStartAt starts i) (Omega.Option.some x)))
          (states.length.sub chosen.length).succ) :=
  Omega.And.intro
    (one_action_exact_decoder_iff_through_start_cutoff step cost sameReading single readingSound
      starts chosen states statesComplete chosenAllowed chosenOnce)
    (fun _ found => one_action_allowed_ambiguity_within_start_cutoff step cost sameReading single
      readingSound starts chosen states statesComplete chosenAllowed chosenOnce found)

/-- The length `n - k + 1` is attained. For all `2 ≤ k ≤ n` some clock with one action, legal
everywhere, and a constant reading has exactly `n` states and exactly `k` allowed starts, each
listed once, and its shortest ambiguous archive has the length `n - k + 1`. For `k = 2` this is the
length `n - 1` of the bound for two given states. -/
theorem start_cutoff_attained (n k : Omega.Nat)
    (atLeastTwo : Omega.Nat.le Omega.Nat.zero.succ.succ k) (atMost : Omega.Nat.le k n) :
    Omega.Exists (fun State : Type =>
      Omega.Exists (fun move : State → State =>
        Omega.Exists (fun charge : State → Omega.Int =>
          Omega.Exists (fun starts : Omega.List State =>
            Omega.Exists (fun states : Omega.List State =>
              Omega.And (∀ x, Omega.Exists (fun i =>
                  Omega.Eq (archiveStartAt states i) (Omega.Option.some x)))
                (Omega.And (∀ i j x,
                    Omega.Eq (archiveStartAt states i) (Omega.Option.some x) →
                    Omega.Eq (archiveStartAt states j) (Omega.Option.some x) → Omega.Eq i j)
                  (Omega.And (Omega.Eq states.length n)
                    (Omega.And (∀ i j x,
                        Omega.Eq (archiveStartAt starts i) (Omega.Option.some x) →
                        Omega.Eq (archiveStartAt starts j) (Omega.Option.some x) → Omega.Eq i j)
                      (Omega.And (Omega.Eq starts.length k)
                        (Omega.And
                          (allowedReplayAmbiguityWithin (oneActionStep move)
                            (oneActionCost charge) matchesUnit
                            (fun x => Omega.Exists (fun i =>
                              Omega.Eq (archiveStartAt starts i) (Omega.Option.some x)))
                            (n.sub k).succ)
                          (Omega.Not
                            (allowedReplayAmbiguityWithin (oneActionStep move)
                              (oneActionCost charge) matchesUnit
                              (fun x => Omega.Exists (fun i =>
                                Omega.Eq (archiveStartAt starts i) (Omega.Option.some x)))
                              (n.sub k))))))))))))) :=
  one_action_attains_start_cutoff n k atLeastTwo atMost

/-- The length `n - k + 1` needs a comparison of readings that decides equality. In the clock
`archiveBlurStep` a missing reading agrees with every recorded one. It has one action, legal
everywhere, four listed states and three different allowed starts. Some archive of length three is
ambiguous, and none of length at most `n - k + 1 = 2` is. -/
theorem equal_readings_needed :
    Omega.And
      (∀ x, Omega.Exists (fun i =>
        Omega.Eq (archiveStartAt archiveBlurStates i) (Omega.Option.some x)))
      (Omega.And
        (∀ i j x, Omega.Eq (archiveStartAt archiveBlurStarts i) (Omega.Option.some x) →
          Omega.Eq (archiveStartAt archiveBlurStarts j) (Omega.Option.some x) → Omega.Eq i j)
        (Omega.And
          (allowedReplayAmbiguityWithin archiveBlurStep archiveBlurCost archiveBlurAgrees
            (fun x => Omega.Exists (fun i =>
              Omega.Eq (archiveStartAt archiveBlurStarts i) (Omega.Option.some x)))
            Omega.Nat.zero.succ.succ.succ)
          (Omega.Not
            (allowedReplayAmbiguityWithin archiveBlurStep archiveBlurCost archiveBlurAgrees
              (fun x => Omega.Exists (fun i =>
                Omega.Eq (archiveStartAt archiveBlurStarts i) (Omega.Option.some x)))
              (archiveBlurStates.length.sub archiveBlurStarts.length).succ)))) :=
  one_action_start_cutoff_needs_equal_readings

end D5.S3.ObserverMemory.Algorithms.ArchiveClock.OneActionClocks
