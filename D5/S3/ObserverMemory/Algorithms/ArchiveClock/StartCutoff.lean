/- GID: D5/S3/ObserverMemory/Algorithms/ArchiveClock/StartCutoff
   generality: G
   mirror-B: D5/B/S3/ObserverMemory/Algorithms/ArchiveClock/StartCutoff
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: The exact length up to which archives must be checked when k of the n states of an archive clock are allowed starts, and clocks that attain it. -/

module
prelude
public import OmegaMath.Computability.ArchiveClockPairBudget
public import OmegaMath.Computability.ArchiveClockStartCutoffSharp
public import OmegaMath.Computability.ArchiveClockTwoActions

/-! How long archives must be checked when the number of allowed starts is known.

A step either is illegal or returns the next state and a reading, and it has an integer cost. An
archive lists actions with their readings. It is ambiguous when it replays from two allowed starts
with different costs. `HasArchiveDecoderThrough … h 0` says that one function of the archive returns
the cost of every successful replay of an archive of length at most `h` from an allowed start.

`archiveStatePairBudget n` is the number `n (n - 1) / 2` of pairs of different states. For `k`
allowed starts among `n` states the cutoff is `1 + n (n - 1) / 2 - k (k - 1) / 2`.

The theorems apply proofs from `Omega.Computability` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.ObserverMemory.Algorithms.ArchiveClock.StartCutoff

open Omega
open Omega.Computability

universe u v w

variable {State : Type u} {Action : Type v} {Reading : Type w}

/-- Exact recovery is decided by archives up to the cutoff. Let `states` list all states and let
`chosen` list different allowed starts, each once. An exact decoder exists exactly when one function
of the archive is correct on all archives of length at most `1 + n(n-1)/2 - k(k-1)/2`, for the
lengths `n` of `states` and `k` of `chosen`. The actions and readings may form infinite types, and
nothing is assumed about the comparison of readings. -/
theorem decoder_iff_through_start_cutoff
    (step : State → Action → Omega.Option (Omega.PProd State Reading))
    (cost : State → Action → Omega.Int) (sameReading : Reading → Reading → Omega.Bool)
    (starts chosen states : Omega.List State)
    (statesComplete : ∀ x,
      Omega.Exists (fun i => Omega.Eq (archiveStartAt states i) (Omega.Option.some x)))
    (chosenAllowed : ∀ i x, Omega.Eq (archiveStartAt chosen i) (Omega.Option.some x) →
      Omega.Exists (fun j => Omega.Eq (archiveStartAt starts j) (Omega.Option.some x)))
    (chosenOnce : ∀ i j x, Omega.Eq (archiveStartAt chosen i) (Omega.Option.some x) →
      Omega.Eq (archiveStartAt chosen j) (Omega.Option.some x) → Omega.Eq i j) :
    Omega.Iff (HasExactArchiveDecoder step cost sameReading starts)
      (HasArchiveDecoderThrough step cost sameReading starts
        ((archiveStatePairBudget states.length).sub
          (archiveStatePairBudget chosen.length)).succ Omega.Nat.zero) :=
  exact_archive_decoder_iff_through_start_cutoff step cost sameReading starts chosen states
    statesComplete chosenAllowed chosenOnce

/-- Exact recovery or an ambiguous archive within the cutoff. Let the comparisons decide equality of
states and of readings, and let the actions and the states be listed. Then an exact decoder exists,
or two allowed starts and one archive of length `L` give two successful replays with different
costs, where `1 ≤ L ≤ 1 + n(n-1)/2 - k(k-1)/2` and no shorter archive is ambiguous. Here `n` is the
length of `states`, and `k` is the length of `chosen`, which lists different allowed starts. -/
theorem decoder_or_ambiguity_within_start_cutoff
    (step : State → Action → Omega.Option (Omega.PProd State Reading))
    (cost : State → Action → Omega.Int)
    (sameReading : Reading → Reading → Omega.Bool) (sameState : State → State → Omega.Bool)
    (stateSound : ∀ x y, Omega.Iff (Omega.Eq (sameState x y) Omega.Bool.true) (Omega.Eq x y))
    (readingSound : ∀ a b, Omega.Iff (Omega.Eq (sameReading a b) Omega.Bool.true) (Omega.Eq a b))
    (actions : Omega.List Action) (starts chosen states : Omega.List State)
    (actionsComplete : ∀ a,
      Omega.Exists (fun i => Omega.Eq (archiveStartAt actions i) (Omega.Option.some a)))
    (statesComplete : ∀ x,
      Omega.Exists (fun i => Omega.Eq (archiveStartAt states i) (Omega.Option.some x)))
    (chosenAllowed : ∀ i x, Omega.Eq (archiveStartAt chosen i) (Omega.Option.some x) →
      Omega.Exists (fun j => Omega.Eq (archiveStartAt starts j) (Omega.Option.some x)))
    (chosenOnce : ∀ i j x, Omega.Eq (archiveStartAt chosen i) (Omega.Option.some x) →
      Omega.Eq (archiveStartAt chosen j) (Omega.Option.some x) → Omega.Eq i j) :
    Omega.Or (HasExactArchiveDecoder step cost sameReading starts)
      (Omega.Exists (fun hit : ArchiveMismatch Action Reading =>
        Omega.And (archiveMismatchReplays step cost sameReading starts hit)
          (Omega.And (Omega.Nat.le Omega.Nat.one hit.archive.length)
            (Omega.And (Omega.Nat.le hit.archive.length
                ((archiveStatePairBudget states.length).sub
                  (archiveStatePairBudget chosen.length)).succ)
              (Omega.Not (allowedReplayAmbiguityWithin step cost sameReading
                (fun x => Omega.Exists (fun i =>
                  Omega.Eq (archiveStartAt starts i) (Omega.Option.some x)))
                hit.archive.length.pred)))))) :=
  exact_archive_decoder_or_ambiguity_within_start_cutoff step cost sameReading sameState stateSound
    readingSound actions starts chosen states actionsComplete statesComplete chosenAllowed
    chosenOnce

/-- The cutoff is attained. Twice `archiveStatePairBudget j` is `j (j - 1)` for every `j`. For all
`2 ≤ k ≤ n` some clock with one reading has exactly `n` states and exactly `k` allowed starts, each
listed once, and its shortest ambiguous archive has the length `1 + n(n-1)/2 - k(k-1)/2`. Its
actions are the seven elements of `ArchiveWingAction`, the same for all `k` and `n`. -/
theorem start_cutoff_attained (n k : Omega.Nat)
    (atLeastTwo : Omega.Nat.le Omega.Nat.zero.succ.succ k) (atMost : Omega.Nat.le k n) :
    Omega.And
      (∀ j, Omega.Eq ((archiveStatePairBudget j).add (archiveStatePairBudget j)) (j.mul j.pred))
      (Omega.Exists (fun State : Type =>
        Omega.Exists (fun step : State → ArchiveWingAction →
            Omega.Option (Omega.PProd State Omega.Unit) =>
          Omega.Exists (fun cost : State → ArchiveWingAction → Omega.Int =>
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
                            (allowedReplayAmbiguityWithin step cost (fun _ _ => Omega.Bool.true)
                              (fun x => Omega.Exists (fun i =>
                                Omega.Eq (archiveStartAt starts i) (Omega.Option.some x)))
                              ((archiveStatePairBudget n).sub (archiveStatePairBudget k)).succ)
                            (Omega.Not
                              (allowedReplayAmbiguityWithin step cost
                                (fun _ _ => Omega.Bool.true)
                                (fun x => Omega.Exists (fun i =>
                                  Omega.Eq (archiveStartAt starts i) (Omega.Option.some x)))
                                ((archiveStatePairBudget n).sub
                                  (archiveStatePairBudget k))))))))))))))) :=
  Omega.And.intro archiveStatePairBudget_twice (seven_actions_attain_start_cutoff n k atLeastTwo
    atMost)

/-- The cutoff counts different starts. In the clock `archiveTripleStep` with three states, let the
starts be listed as 0, 0 and 1. Some archive of length three is ambiguous, but none as short as the
number that the cutoff formula gives for `n = 3` and the length `k = 3` of this list. -/
theorem repeated_starts_do_not_count :
    Omega.And
      (allowedReplayAmbiguityWithin archiveTripleStep archiveTripleCost
        (fun _ _ => Omega.Bool.true)
        (fun x => Omega.Exists (fun i => Omega.Eq
          (archiveStartAt (Omega.List.cons ArchiveTriple.first archiveTripleStarts) i)
          (Omega.Option.some x)))
        Omega.Nat.zero.succ.succ.succ)
      (Omega.Not (allowedReplayAmbiguityWithin archiveTripleStep archiveTripleCost
        (fun _ _ => Omega.Bool.true)
        (fun x => Omega.Exists (fun i => Omega.Eq
          (archiveStartAt (Omega.List.cons ArchiveTriple.first archiveTripleStarts) i)
          (Omega.Option.some x)))
        ((archiveStatePairBudget archiveTripleList.length).sub
          (archiveStatePairBudget
            (Omega.List.cons ArchiveTriple.first archiveTripleStarts).length)).succ)) :=
  repeated_start_exceeds_start_cutoff

/-- Two actions that are legal everywhere attain the bound for all pairs. For every `n ≥ 2` some
clock has exactly `n` states and two actions, each of which is legal in every state and permutes the
states, and its shortest ambiguous archive has the length `n(n-1)/2`. The reading of an action may
depend on the state. -/
theorem two_total_actions_attain_pair_bound (n : Omega.Nat)
    (atLeastTwo : Omega.Nat.le Omega.Nat.zero.succ.succ n) :
    Omega.Exists (fun State : Type =>
      Omega.Exists (fun move : State → ArchiveRotorAction → State =>
        Omega.Exists (fun reading : State → ArchiveRotorAction → Omega.Nat =>
          Omega.Exists (fun cost : State → ArchiveRotorAction → Omega.Int =>
            Omega.Exists (fun starts : Omega.List State =>
              Omega.Exists (fun states : Omega.List State =>
                Omega.And (∀ a, Omega.Exists (fun back : State → State =>
                    ∀ x, Omega.And (Omega.Eq (back (move x a)) x) (Omega.Eq (move (back x) a) x)))
                  (Omega.And (∀ x, Omega.Exists (fun i =>
                      Omega.Eq (archiveStartAt states i) (Omega.Option.some x)))
                    (Omega.And (∀ i j x,
                        Omega.Eq (archiveStartAt states i) (Omega.Option.some x) →
                        Omega.Eq (archiveStartAt states j) (Omega.Option.some x) → Omega.Eq i j)
                      (Omega.And (Omega.Eq states.length n)
                        (Omega.And
                          (allowedReplayAmbiguityWithin (archiveTotalStep move reading) cost
                            Omega.Nat.beq
                            (fun x => Omega.Exists (fun i =>
                              Omega.Eq (archiveStartAt starts i) (Omega.Option.some x)))
                            (archiveStatePairBudget n))
                          (Omega.Not
                            (allowedReplayAmbiguityWithin (archiveTotalStep move reading) cost
                              Omega.Nat.beq
                              (fun x => Omega.Exists (fun i =>
                                Omega.Eq (archiveStartAt starts i) (Omega.Option.some x)))
                              (archiveStatePairBudget n).pred)))))))))))) :=
  two_total_actions_attain_pair_budget n atLeastTwo

end D5.S3.ObserverMemory.Algorithms.ArchiveClock.StartCutoff
