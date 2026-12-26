/- GID: D5/S3/ObserverMemory/Algorithms/ArchiveClock/UniformRadius
   generality: G
   mirror-B: D5/B/S3/ObserverMemory/Algorithms/ArchiveClock/UniformRadius
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: The least error of a clock estimate for one archive, and finite criteria for a uniform error over all archives. -/

module
prelude
public import OmegaMath.Computability.ArchiveClockUniformRadius

/-! Integer estimates of an archive clock from the recorded actions and readings.

A step either is illegal or returns the next state and a reading, and it has an integer cost. An
archive lists actions with their readings. A replay from a state succeeds when every action is
legal and every reading agrees with the record, and it returns the accumulated cost.

The theorems apply proofs from `Omega.Computability` of OmegaMath, in the modules
`ArchiveClockApproximation` and `ArchiveClockUniformRadius`.
-/

public section

namespace D5.S3.ObserverMemory.Algorithms.ArchiveClock.UniformRadius

open Omega
open Omega.Computability

universe u v w

variable {State : Type u} {Action : Type v} {Reading : Type w}

/-- The estimate computed for one archive is optimal. If `approximateArchiveClock` returns an
integer estimate and a radius, the estimate is within the radius of the cost of every successful
replay from a listed start, and every estimate and radius with this property have a radius at least
as large. -/
theorem archive_estimate_optimal
    (step : State → Action → Omega.Option (Omega.PProd State Reading))
    (cost : State → Action → Omega.Int)
    (sameReading : Reading → Reading → Omega.Bool) (starts : Omega.List State)
    (archive : Omega.List (Omega.PProd Action Reading)) (answer : Omega.PProd Omega.Int Omega.Nat)
    (returned : Omega.Eq (approximateArchiveClock step cost sameReading starts archive)
      (Omega.Option.some answer)) :
    Omega.And (archiveEstimateFits step cost sameReading starts archive answer.fst answer.snd)
      (∀ (estimate : Omega.Int) (radius : Omega.Nat),
        archiveEstimateFits step cost sameReading starts archive estimate radius →
          Omega.Nat.le answer.snd radius) :=
  approximateArchiveClock_optimal step cost sameReading starts archive answer returned

/-- When no estimate is returned, no replay succeeds. If `approximateArchiveClock` returns `none`,
then no integer is the cost of a successful replay of the archive from a listed start. Hence every
archive with a successful replay from a listed start has an estimate. -/
theorem no_estimate_excludes_replays
    (step : State → Action → Omega.Option (Omega.PProd State Reading))
    (cost : State → Action → Omega.Int)
    (sameReading : Reading → Reading → Omega.Bool) (starts : Omega.List State)
    (archive : Omega.List (Omega.PProd Action Reading))
    (missing : Omega.Eq (approximateArchiveClock step cost sameReading starts archive)
      Omega.Option.none) :
    ∀ total, Omega.Not (archivePossibleCost step cost sameReading starts archive total) :=
  approximateArchiveClock_none step cost sameReading starts archive missing

/-- The finite criterion for a uniform error, with a list of pairs. Let the reading comparison
decide equality and let any two states be equal or different. Let `pairs` contain every ordered pair
of different states that a common archive reaches from two listed starts. An integer estimate that
reads the archive alone has error at most `radius` on every successful replay from a listed start
exactly when, for every two listed starts, each closed synchronized archive at a reachable pair of
states has the same cost on both sides, and two replays of a common archive no longer than `pairs`
have costs that differ by at most twice `radius`. -/
theorem uniform_radius_iff_pair_cover
    (step : State → Action → Omega.Option (Omega.PProd State Reading))
    (cost : State → Action → Omega.Int)
    (sameReading : Reading → Reading → Omega.Bool) (starts : Omega.List State)
    (pairs : Omega.List (Omega.PProd State State)) (radius : Omega.Nat)
    (readingSound : ∀ a b, Omega.Iff (Omega.Eq (sameReading a b) Omega.Bool.true) (Omega.Eq a b))
    (stateCases : ∀ x y : State, Omega.Or (Omega.Eq x y) (Omega.Not (Omega.Eq x y)))
    (covered : ForArchiveStartPairs starts (fun x y =>
      ∀ {record finish weight}, Omega.Not (Omega.Eq finish.fst finish.snd) →
        archiveWeightedWalk step cost record (Omega.PProd.mk x y) finish weight →
          Omega.Exists (fun i => Omega.Eq (archiveStartAt pairs i) (Omega.Option.some finish)))) :
    Omega.Iff (HasUniformArchiveDecoder step cost sameReading starts radius)
      (ArchiveRadiusCertificateAt step cost sameReading starts pairs.length (radius.add radius)) :=
  archive_uniform_radius_iff_pair_cover step cost sameReading starts pairs radius readingSound
    stateCases covered

/-- The finite criterion for a uniform error. Let the reading comparison decide equality, let any
two states be equal or different, and let `states` list every state. An integer estimate that reads
the archive alone has error at most `radius` on every successful replay from a listed start exactly
when, for every two listed starts, each closed synchronized archive at a reachable pair of states
has the same cost on both sides, and two replays of a common archive of length at most
`n * (n - 1)` have costs that differ by at most twice `radius`, where `n` is the length of
`states`. -/
theorem uniform_radius_iff
    (step : State → Action → Omega.Option (Omega.PProd State Reading))
    (cost : State → Action → Omega.Int)
    (sameReading : Reading → Reading → Omega.Bool) (starts states : Omega.List State)
    (radius : Omega.Nat)
    (readingSound : ∀ a b, Omega.Iff (Omega.Eq (sameReading a b) Omega.Bool.true) (Omega.Eq a b))
    (stateCases : ∀ x y : State, Omega.Or (Omega.Eq x y) (Omega.Not (Omega.Eq x y)))
    (complete : ∀ x, Omega.Exists (fun i => Omega.Eq (archiveStartAt states i)
      (Omega.Option.some x))) :
    Omega.Iff (HasUniformArchiveDecoder step cost sameReading starts radius)
      (ArchiveRadiusCertificateAt step cost sameReading starts
        (states.length.mul states.length.pred) (radius.add radius)) :=
  archive_uniform_radius_iff step cost sameReading starts states radius readingSound stateCases
    complete

/-- The least uniform error. Under the hypotheses of the finite criterion, suppose that the zero
closed differences hold, that `spread` bounds the cost difference on every common archive of length
at most `n * (n - 1)`, and that two replays of such an archive from listed starts have costs whose
difference is `spread`. Then `radius` is a uniform error exactly when it is at least half of
`spread`, rounded up. -/
theorem least_uniform_radius_iff
    (step : State → Action → Omega.Option (Omega.PProd State Reading))
    (cost : State → Action → Omega.Int)
    (sameReading : Reading → Reading → Omega.Bool) (starts states : Omega.List State)
    (spread radius : Omega.Nat)
    (readingSound : ∀ a b, Omega.Iff (Omega.Eq (sameReading a b) Omega.Bool.true) (Omega.Eq a b))
    (stateCases : ∀ x y : State, Omega.Or (Omega.Eq x y) (Omega.Not (Omega.Eq x y)))
    (complete : ∀ x, Omega.Exists (fun i => Omega.Eq (archiveStartAt states i)
      (Omega.Option.some x)))
    (bounded : ArchiveRadiusCertificateAt step cost sameReading starts
      (states.length.mul states.length.pred) spread)
    (i j : Omega.Nat) (x y : State)
    (startLeft : Omega.Eq (archiveStartAt starts i) (Omega.Option.some x))
    (startRight : Omega.Eq (archiveStartAt starts j) (Omega.Option.some y))
    (archive : Omega.List (Omega.PProd Action Reading))
    (short : Omega.Nat.le archive.length (states.length.mul states.length.pred))
    (left right : Omega.Int)
    (replayLeft : Omega.Eq (replayArchiveClock step cost sameReading archive x)
      (Omega.Option.some left))
    (replayRight : Omega.Eq (replayArchiveClock step cost sameReading archive y)
      (Omega.Option.some right))
    (attained : Omega.Eq (left.sub right) (Omega.Int.ofNat spread)) :
    Omega.Iff (HasUniformArchiveDecoder step cost sameReading starts radius)
      (Omega.Nat.le (archiveRoundedHalf spread) radius) :=
  archive_least_uniform_radius_iff step cost sameReading starts states spread radius readingSound
    stateCases complete bounded i j x y startLeft startRight archive short left right replayLeft
    replayRight attained

end D5.S3.ObserverMemory.Algorithms.ArchiveClock.UniformRadius
