/- GID: D5/S3/ObserverMemory/Algorithms/ArchiveClock/ExactRecovery
   generality: G
   mirror-B: D5/B/S3/ObserverMemory/Algorithms/ArchiveClock/ExactRecovery
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: When an archive determines the accumulated cost exactly, and the sharp length bound for a shortest ambiguous archive. -/

module
prelude
public import OmegaMath.Computability.ArchiveClockPairBudget

/-! Exact recovery of an archive clock from the recorded actions and readings.

A step either is illegal or returns the next state and a reading, and it has an integer cost. An
archive lists actions with their readings. A replay from a state succeeds when every action is legal
and every reading agrees with the record, and it returns the accumulated cost. An exact decoder is a
function of the archive alone that returns the cost of every successful replay from a listed start.

The theorems apply proofs from `Omega.Computability` of OmegaMath, in the modules
`ArchiveClockRecovery` and `ArchiveClockPairBudget`.
-/

public section

namespace D5.S3.ObserverMemory.Algorithms.ArchiveClock.ExactRecovery

open Omega
open Omega.Computability

universe u v w

variable {State : Type u} {Action : Type v} {Reading : Type w}

/-- Exact recovery and equal costs. An exact decoder exists exactly when any two successful replays
of one archive from listed starts have equal costs. The theorem assumes nothing about the comparison
of readings, and the states, actions and readings may form infinite types. -/
theorem exact_recovery_iff_equal_costs
    (step : State → Action → Omega.Option (Omega.PProd State Reading))
    (cost : State → Action → Omega.Int)
    (sameReading : Reading → Reading → Omega.Bool) (starts : Omega.List State) :
    Omega.Iff (HasExactArchiveDecoder step cost sameReading starts)
      (ForArchiveStartPairs starts (fun x y => ∀ archive left right,
        Omega.Eq (replayArchiveClock step cost sameReading archive x) (Omega.Option.some left) →
        Omega.Eq (replayArchiveClock step cost sameReading archive y) (Omega.Option.some right) →
          Omega.Eq left right)) :=
  exact_archive_decoder_iff step cost sameReading starts

/-- Exact recovery and single steps. Let the comparison of readings decide equality. An exact
decoder exists exactly when the following holds for every pair of states that one archive reaches
from two listed starts: whenever the same action is legal at both states and returns equal readings,
its two costs are equal. The states, actions and readings may form infinite types. -/
theorem exact_recovery_iff_reachable_steps
    (step : State → Action → Omega.Option (Omega.PProd State Reading))
    (cost : State → Action → Omega.Int)
    (sameReading : Reading → Reading → Omega.Bool)
    (readingSound : ∀ a b, Omega.Iff (Omega.Eq (sameReading a b) Omega.Bool.true) (Omega.Eq a b))
    (starts : Omega.List State) :
    Omega.Iff (HasExactArchiveDecoder step cost sameReading starts)
      (ReachableEdgesHaveEqualCost step cost starts) :=
  exact_archive_decoder_iff_reachable_edges step cost sameReading readingSound starts

/-- Exact recovery or a short ambiguous archive. Let the comparisons decide equality of states and
of readings, let `actions` list every action and let `states` list every state. Then an exact
decoder exists, or two listed starts and one archive of length `L` give two successful replays with
different costs, where `1 ≤ L`, `L + L ≤ n * (n - 1)` for the length `n` of `states`, and no archive
shorter than `L` has this property. The two alternatives exclude each other. The list of actions
and the comparison of states serve only to decide which alternative holds. The length bound needs
the complete list of states. -/
theorem exact_recovery_or_shortest_ambiguity
    (step : State → Action → Omega.Option (Omega.PProd State Reading))
    (cost : State → Action → Omega.Int)
    (sameReading : Reading → Reading → Omega.Bool) (sameState : State → State → Omega.Bool)
    (stateSound : ∀ x y, Omega.Iff (Omega.Eq (sameState x y) Omega.Bool.true) (Omega.Eq x y))
    (readingSound : ∀ a b, Omega.Iff (Omega.Eq (sameReading a b) Omega.Bool.true) (Omega.Eq a b))
    (actions : Omega.List Action) (starts states : Omega.List State)
    (actionsComplete : ∀ a,
      Omega.Exists (fun j => Omega.Eq (archiveStartAt actions j) (Omega.Option.some a)))
    (statesComplete : ∀ x,
      Omega.Exists (fun j => Omega.Eq (archiveStartAt states j) (Omega.Option.some x))) :
    Omega.And
      (Omega.Or (HasExactArchiveDecoder step cost sameReading starts)
        (Omega.Exists (fun hit : ArchiveMismatch Action Reading =>
          Omega.And (archiveMismatchReplays step cost sameReading starts hit)
            (Omega.And (Omega.Nat.le Omega.Nat.one hit.archive.length)
              (Omega.And (Omega.Nat.le (hit.archive.length.add hit.archive.length)
                  (states.length.mul states.length.pred))
                (Omega.Not (allowedReplayAmbiguityWithin step cost sameReading
                  (fun x => Omega.Exists (fun j =>
                    Omega.Eq (archiveStartAt starts j) (Omega.Option.some x)))
                  hit.archive.length.pred)))))))
      (HasExactArchiveDecoder step cost sameReading starts →
        ∀ hit, Omega.Not (archiveMismatchReplays step cost sameReading starts hit)) :=
  Omega.And.intro
    (exact_archive_decoder_or_short_ambiguity step cost sameReading sameState stateSound
      readingSound actions starts states actionsComplete statesComplete)
    (exact_archive_decoder_excludes_ambiguity step cost sameReading starts)

/-- The length bound is attained with a fixed number of actions. The type `ArchiveLineAction` has
five elements. For every `n ≥ 2` some clock with these five actions, a single reading and exactly
`n` states, which are listed once each, has two listed starts and one archive that replays from both
with different costs, and the shortest such archive has length `L` with `L + L = n * (n - 1)`. -/
theorem five_actions_attain_length_bound (n : Omega.Nat)
    (atLeastTwo : Omega.Nat.le Omega.Nat.zero.succ.succ n) :
    Omega.Exists (fun shortest : Omega.Nat =>
      Omega.And (Omega.Eq (shortest.add shortest) (n.mul n.pred))
        (Omega.Exists (fun State : Type =>
          Omega.Exists (fun step : State → ArchiveLineAction →
              Omega.Option (Omega.PProd State Omega.Unit) =>
            Omega.Exists (fun cost : State → ArchiveLineAction → Omega.Int =>
              Omega.Exists (fun starts : Omega.List State =>
                Omega.Exists (fun states : Omega.List State =>
                  Omega.And (∀ x, Omega.Exists (fun i =>
                      Omega.Eq (archiveStartAt states i) (Omega.Option.some x)))
                    (Omega.And (∀ i j x,
                        Omega.Eq (archiveStartAt states i) (Omega.Option.some x) →
                        Omega.Eq (archiveStartAt states j) (Omega.Option.some x) → Omega.Eq i j)
                      (Omega.And (Omega.Eq states.length n)
                        (Omega.And
                          (allowedReplayAmbiguityWithin step cost (fun _ _ => Omega.Bool.true)
                            (fun x => Omega.Exists (fun i =>
                              Omega.Eq (archiveStartAt starts i) (Omega.Option.some x)))
                            shortest)
                          (Omega.Not
                            (allowedReplayAmbiguityWithin step cost (fun _ _ => Omega.Bool.true)
                              (fun x => Omega.Exists (fun i =>
                                Omega.Eq (archiveStartAt starts i) (Omega.Option.some x)))
                              shortest.pred)))))))))))) :=
  Omega.Exists.intro (archiveStatePairBudget n)
    (Omega.And.intro (archiveStatePairBudget_twice n)
      (five_actions_attain_pair_budget n atLeastTwo))

end D5.S3.ObserverMemory.Algorithms.ArchiveClock.ExactRecovery
