/- GID: D5/S3/ObserverMemory/Algorithms/ArchiveClock/MismatchSearch
   generality: G
   mirror-B: D5/B/S3/ObserverMemory/Algorithms/ArchiveClock/MismatchSearch
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: An archive returned by breadth-first search has two costs. With all actions listed it is shortest and an empty queue certifies agreement. For n states n(n-1)/2 scans suffice. -/

module
prelude
public import OmegaMath.Computability.ArchiveClockSearch

/-! Breadth-first search over pairs of states for an archive with two different costs.

`searchArchiveClock` starts from the pairs of listed starts, scans at most `fuel` queued pairs and
tries the listed actions in order. Its result is one of `mismatch`, with the two start positions
and the archive found, `exhausted`, when the queue is empty, and `fuelExhausted`, when pairs remain
in the queue after `fuel` scans.

The theorems apply proofs from `Omega.Computability` of OmegaMath, in the module
`ArchiveClockSearch`.
-/

public section

namespace D5.S3.ObserverMemory.Algorithms.ArchiveClock.MismatchSearch

open Omega
open Omega.Computability

universe u v w

variable {State : Type u} {Action : Type v} {Reading : Type w}

/-- A returned mismatch is genuine. Let the comparisons of readings and of costs decide equality. If
the search returns `mismatch`, then the archive replays from the two recorded start positions with
different costs, and it has at least one and at most `fuel` actions. The list `actions` may omit
actions, and the theorem assumes nothing about the comparison of states. -/
theorem returned_mismatch_replays
    (sameState : State → State → Omega.Bool) (sameReading : Reading → Reading → Omega.Bool)
    (readingSound : ∀ a b, Omega.Iff (Omega.Eq (sameReading a b) Omega.Bool.true) (Omega.Eq a b))
    (sameCost : Omega.Int → Omega.Int → Omega.Bool)
    (costSound : ∀ a b, Omega.Iff (Omega.Eq (sameCost a b) Omega.Bool.true) (Omega.Eq a b))
    (step : State → Action → Omega.Option (Omega.PProd State Reading))
    (cost : State → Action → Omega.Int)
    (actions : Omega.List Action) (starts : Omega.List State) (fuel : Omega.Nat)
    (hit : ArchiveMismatch Action Reading)
    (found : Omega.Eq
      (searchArchiveClock sameState sameReading sameCost step cost actions starts fuel)
      (ArchiveSearchResult.mismatch hit)) :
    Omega.And (archiveMismatchReplays step cost sameReading starts hit)
      (Omega.And (Omega.Nat.le Omega.Nat.one hit.archive.length)
        (Omega.Nat.le hit.archive.length fuel)) :=
  Omega.And.intro
    (searchArchiveClock_sound sameState sameReading readingSound sameCost costSound step cost
      actions starts fuel hit found)
    (searchArchiveClock_length_bounds sameState sameReading sameCost step cost actions starts fuel
      hit found)

/-- A returned mismatch is shortest. Let the three comparisons decide equality of states, readings
and costs, and let `actions` list every action. If the search returns `mismatch`, then no archive
shorter than the one returned replays with different costs from two listed starts. -/
theorem returned_mismatch_shortest
    (sameState : State → State → Omega.Bool)
    (stateSound : ∀ x y, Omega.Iff (Omega.Eq (sameState x y) Omega.Bool.true) (Omega.Eq x y))
    (sameReading : Reading → Reading → Omega.Bool)
    (readingSound : ∀ a b, Omega.Iff (Omega.Eq (sameReading a b) Omega.Bool.true) (Omega.Eq a b))
    (sameCost : Omega.Int → Omega.Int → Omega.Bool)
    (costSound : ∀ a b, Omega.Iff (Omega.Eq (sameCost a b) Omega.Bool.true) (Omega.Eq a b))
    (step : State → Action → Omega.Option (Omega.PProd State Reading))
    (cost : State → Action → Omega.Int)
    (actions : Omega.List Action) (starts : Omega.List State) (fuel : Omega.Nat)
    (actionsComplete : ∀ a,
      Omega.Exists (fun j => Omega.Eq (archiveStartAt actions j) (Omega.Option.some a)))
    (hit : ArchiveMismatch Action Reading)
    (found : Omega.Eq
      (searchArchiveClock sameState sameReading sameCost step cost actions starts fuel)
      (ArchiveSearchResult.mismatch hit)) :
    Omega.Not (allowedReplayAmbiguityWithin step cost sameReading
      (fun x => Omega.Exists (fun j => Omega.Eq (archiveStartAt starts j) (Omega.Option.some x)))
      hit.archive.length.pred) :=
  searchArchiveClock_shortest sameState stateSound sameReading readingSound sameCost costSound step
    cost actions starts fuel actionsComplete hit found

/-- An empty queue certifies agreement. Let the three comparisons decide equality and let `actions`
list every action. If the search returns `exhausted`, then any two successful replays of one
archive from listed starts have equal costs. The archive may have any length. -/
theorem exhausted_replays_agree
    (sameState : State → State → Omega.Bool)
    (stateSound : ∀ x y, Omega.Iff (Omega.Eq (sameState x y) Omega.Bool.true) (Omega.Eq x y))
    (sameReading : Reading → Reading → Omega.Bool)
    (readingSound : ∀ a b, Omega.Iff (Omega.Eq (sameReading a b) Omega.Bool.true) (Omega.Eq a b))
    (sameCost : Omega.Int → Omega.Int → Omega.Bool)
    (costSound : ∀ a b, Omega.Iff (Omega.Eq (sameCost a b) Omega.Bool.true) (Omega.Eq a b))
    (step : State → Action → Omega.Option (Omega.PProd State Reading))
    (cost : State → Action → Omega.Int)
    (actions : Omega.List Action) (starts : Omega.List State) (fuel : Omega.Nat)
    (actionsComplete : ∀ a,
      Omega.Exists (fun j => Omega.Eq (archiveStartAt actions j) (Omega.Option.some a)))
    (exhausted : Omega.Eq
      (searchArchiveClock sameState sameReading sameCost step cost actions starts fuel)
      ArchiveSearchResult.exhausted)
    (archive : Omega.List (Omega.PProd Action Reading)) (i j : Omega.Nat) (x y : State)
    (left right : Omega.Int)
    (startLeft : Omega.Eq (archiveStartAt starts i) (Omega.Option.some x))
    (startRight : Omega.Eq (archiveStartAt starts j) (Omega.Option.some y))
    (replayLeft : Omega.Eq (replayArchiveClock step cost sameReading archive x)
      (Omega.Option.some left))
    (replayRight : Omega.Eq (replayArchiveClock step cost sameReading archive y)
      (Omega.Option.some right)) :
    Omega.Eq left right :=
  searchArchiveClock_exhausted_replay_agreement sameState stateSound sameReading readingSound
    sameCost costSound step cost actions starts fuel actionsComplete exhausted archive i j x y left
    right startLeft startRight replayLeft replayRight

/-- A sufficient number of scans. Let the state comparison decide equality and let `states` list
every state. If `fuel` is at least the number of unordered pairs of distinct positions in
`states`, which is `n * (n - 1) / 2` for a list of length `n`, then the search does not return
`fuelExhausted`. The theorem assumes nothing about the comparisons of readings and costs or about
the list of actions. -/
theorem pair_budget_suffices
    (sameState : State → State → Omega.Bool)
    (stateSound : ∀ x y, Omega.Iff (Omega.Eq (sameState x y) Omega.Bool.true) (Omega.Eq x y))
    (sameReading : Reading → Reading → Omega.Bool) (sameCost : Omega.Int → Omega.Int → Omega.Bool)
    (step : State → Action → Omega.Option (Omega.PProd State Reading))
    (cost : State → Action → Omega.Int)
    (actions : Omega.List Action) (starts states : Omega.List State) (fuel : Omega.Nat)
    (statesComplete : ∀ x,
      Omega.Exists (fun j => Omega.Eq (archiveStartAt states j) (Omega.Option.some x)))
    (enough : Omega.Nat.le (archiveStatePairBudget states.length) fuel) :
    Omega.Not (Omega.Eq
      (searchArchiveClock sameState sameReading sameCost step cost actions starts fuel)
      ArchiveSearchResult.fuelExhausted) :=
  searchArchiveClock_decidesWithinPairBudget sameState stateSound sameReading sameCost step cost
    actions starts states fuel statesComplete enough

end D5.S3.ObserverMemory.Algorithms.ArchiveClock.MismatchSearch
