/- GID: D5/S3/ObserverMemory/Algorithms/ArchiveClock/TwoThreePeriods
   generality: G
   mirror-B: D5/B/S3/ObserverMemory/Algorithms/ArchiveClock/TwoThreePeriods
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Clocks on cycles in the ratio two to three whose cost difference triples one step before the common return. -/

module
prelude
public import OmegaMath.Computability.ArchivePeriod.TwoThree

/-! Two clocks whose periods have the ratio two to three.

One action moves from state to state, and every step has an integer charge.
`clockPrefixCharge step charge s k` is the total charge of the first `k` steps from `s`, and
`clockPrefixGap step charge left right k` is the total from `left` minus the total from `right`.
The theorem below applies a proof from `Omega.Computability.ArchivePeriod` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.ObserverMemory.Algorithms.ArchiveClock.TwoThreePeriods

open Omega.Computability.ArchivePeriod
open Omega.FiniteOrbit (orbit)

/-- Let `d` be at least two and let `r` be a nonnegative integer. There are a step map, positive
integer charges and two starts that return after `2 * d` and `3 * d` steps, with the mean charge
`4 * r + 1` for both. The difference of the accumulated charges lies between `-2 * r` and `2 * r` at
all steps before `6 * d - 1` and is `6 * r` at the step `6 * d - 1`. -/
theorem gap_triples_at_last_step (d : Omega.Nat) (r : Omega.Int) (large : Omega.Nat.le 2 d)
    (nonnegative : Omega.Int.zero.le r) :
    let State := TwoCycleStates (Omega.Nat.mul 2 d) (Omega.Nat.mul 3 d)
    let mean := ((Omega.Int.ofNat 4).mul r).add Omega.Int.one
    Omega.Exists (fun step : State → State => Omega.Exists (fun charge : State → Omega.Int =>
      Omega.Exists (fun left : State => Omega.Exists (fun right : State =>
        Omega.And (∀ s, Omega.Int.lt Omega.Int.zero (charge s))
        (Omega.And (Omega.Eq (orbit step left (Omega.Nat.mul 2 d)) left)
        (Omega.And (Omega.Eq (orbit step right (Omega.Nat.mul 3 d)) right)
        (Omega.And (Omega.Eq (clockPrefixCharge step charge left (Omega.Nat.mul 2 d))
          ((Omega.Int.ofNat (Omega.Nat.mul 2 d)).mul mean))
        (Omega.And (Omega.Eq (clockPrefixCharge step charge right (Omega.Nat.mul 3 d))
          ((Omega.Int.ofNat (Omega.Nat.mul 3 d)).mul mean))
        (Omega.And (∀ k, Omega.Nat.lt k ((Omega.Nat.mul 6 d).sub 1) →
          Omega.And
            (((Omega.Int.ofNat 2).mul r).neg.le (clockPrefixGap step charge left right k))
            ((clockPrefixGap step charge left right k).le ((Omega.Int.ofNat 2).mul r)))
          (Omega.Eq (clockPrefixGap step charge left right ((Omega.Nat.mul 6 d).sub 1))
            ((Omega.Int.ofNat 6).mul r))))))))))) :=
  archiveClock_two_three_finite_radius_factor_sharp d r large nonnegative

end D5.S3.ObserverMemory.Algorithms.ArchiveClock.TwoThreePeriods
