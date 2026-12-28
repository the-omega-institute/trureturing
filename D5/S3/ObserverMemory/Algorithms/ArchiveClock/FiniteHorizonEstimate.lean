/- GID: D5/S3/ObserverMemory/Algorithms/ArchiveClock/FiniteHorizonEstimate
   generality: G
   mirror-B: D5/B/S3/ObserverMemory/Algorithms/ArchiveClock/FiniteHorizonEstimate
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: The uniform error of clock estimates on archives of bounded length, and when the estimate of one archive exists. -/

module
prelude
public import OmegaMath.Computability.ArchiveClockRecovery

/-! Integer estimates of an archive clock on archives of bounded length.

A step either is illegal or returns the next state and a reading, and it has an integer cost. An
archive lists actions with their readings. A replay from a state succeeds when every action is legal
and every reading agrees with the record, and it returns the accumulated cost.

The theorems apply proofs from `Omega.Computability` of OmegaMath, in the module
`ArchiveClockRecovery`.
-/

public section

namespace D5.S3.ObserverMemory.Algorithms.ArchiveClock.FiniteHorizonEstimate

open Omega
open Omega.Computability

universe u v w

variable {State : Type u} {Action : Type v} {Reading : Type w}

/-- The criterion for archives of bounded length. An integer estimate that reads the archive alone
has error at most `radius` on every successful replay, from a listed start, of an archive of length
at most `horizon` exactly when the following holds: for two such replays of the same archive, the
first cost minus the second is at most twice `radius`. The two starts are arbitrary, so the
condition also bounds the opposite difference. The theorem assumes nothing about the comparison of
readings, and the states, actions and readings may form infinite types. -/
theorem horizon_radius_iff
    (step : State → Action → Omega.Option (Omega.PProd State Reading))
    (cost : State → Action → Omega.Int)
    (sameReading : Reading → Reading → Omega.Bool) (starts : Omega.List State)
    (horizon radius : Omega.Nat) :
    Omega.Iff (HasArchiveDecoderThrough step cost sameReading starts horizon radius)
      (ForArchiveStartPairs starts (fun x y => ∀ archive,
        Omega.Nat.le archive.length horizon → ∀ left right,
          Omega.Eq (replayArchiveClock step cost sameReading archive x) (Omega.Option.some left) →
          Omega.Eq (replayArchiveClock step cost sameReading archive y) (Omega.Option.some right) →
            (left.sub right).le (Omega.Int.ofNat (radius.add radius)))) :=
  archive_decoder_through_iff step cost sameReading starts horizon radius

/-- When one archive has an estimate. The computation `approximateArchiveClock` returns an estimate
for an archive exactly when some replay of the archive from a listed start succeeds. -/
theorem estimate_returned_iff_replay_exists
    (step : State → Action → Omega.Option (Omega.PProd State Reading))
    (cost : State → Action → Omega.Int)
    (sameReading : Reading → Reading → Omega.Bool) (starts : Omega.List State)
    (archive : Omega.List (Omega.PProd Action Reading)) :
    Omega.Iff
      (Omega.Exists (fun answer =>
        Omega.Eq (approximateArchiveClock step cost sameReading starts archive)
          (Omega.Option.some answer)))
      (Omega.Exists (fun total =>
        archivePossibleCost step cost sameReading starts archive total)) :=
  approximateArchiveClock_some_iff step cost sameReading starts archive

end D5.S3.ObserverMemory.Algorithms.ArchiveClock.FiniteHorizonEstimate
