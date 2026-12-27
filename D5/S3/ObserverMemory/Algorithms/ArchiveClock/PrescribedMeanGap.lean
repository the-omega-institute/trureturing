/- GID: D5/S3/ObserverMemory/Algorithms/ArchiveClock/PrescribedMeanGap
   generality: G
   mirror-B: D5/B/S3/ObserverMemory/Algorithms/ArchiveClock/PrescribedMeanGap
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: The greatest directed cost difference of two periodic clocks with a common mean and observed tolerances, as a least walk weight, with bounds from the mean. -/

module
prelude
public import OmegaMath.Computability.ArchivePeriod.GreatestGap

/-! Two clocks with the same mean charge and observed tolerances.

One action moves from state to state, and every step has a positive integer charge. Two starts
return after `p` and after `q` steps, and the charges of these cycles are `p * t / d` and
`q * t / d`, where `d` divides both periods, so both clocks have the mean charge `t / d`. At every
step `k` below `p + q - gcd p q` the accumulated charges of the two clocks differ by at most
`observed k`. `IsGreatestGap p q d t observed k g` says that `g` is the greatest value, over all
such pairs of clocks with states in the lowest universe, of the charge that the clock of period `p`
has accumulated after `k` steps minus the charge that the clock of period `q` has accumulated.

The phases of the two clocks are the remainders of the step modulo `p` and modulo `q`. In
`RateLimitedEdge` the two phases observed at the step `k` are joined in both directions with the
weight `observed k`, and the two initial phases are joined with the weight zero. The phase at the
step `k + 1` also has an edge to the phase of the same clock at the step `k`, with the weight
`(k + 1) * t / d - k * t / d - 1`, where both quotients are rounded down. In `WeightedOriginEdge`
only the observed pairs are joined and the two initial phases are one vertex. The theorems apply
proofs from `Omega.Computability.ArchivePeriod` of OmegaMath.
-/

public section

namespace D5.S3.ObserverMemory.Algorithms.ArchiveClock.PrescribedMeanGap

open Omega.Computability.ArchivePeriod

/-- Let `d` divide both periods and let the mean charge `t / d` be at least one. At every step the
greatest gap exists. It is the least weight of a walk from the phase of the second clock to the
phase of the first clock. -/
theorem greatest_gap_is_least_walk_weight {p q : Omega.Nat}
    (hp : Omega.Nat.lt Omega.Nat.zero p) (hq : Omega.Nat.lt Omega.Nat.zero q) {d t : Omega.Nat}
    (positive : Omega.Nat.lt Omega.Nat.zero d) (mean : Omega.Nat.le d t)
    (first : Omega.Arithmetic.Dvd d p) (second : Omega.Arithmetic.Dvd d q)
    (observed : Omega.Nat → Omega.Nat) (tick : Omega.Nat) :
    Omega.Exists (fun gap : Omega.Nat =>
      Omega.And (IsGreatestGap p q d t observed tick (Omega.Int.ofNat gap))
        (Omega.And
          (WeightedWalk
            (RateLimitedEdge p q hp hq observed (fixedRateSlack d t) (fixedRateSlack d t))
            (rightAt p q hq tick) gap (leftAt p q hp tick))
          (∀ n, WeightedWalk
            (RateLimitedEdge p q hp hq observed (fixedRateSlack d t) (fixedRateSlack d t))
            (rightAt p q hq tick) n (leftAt p q hp tick) → Omega.Nat.le gap n))) :=
  exists_greatest_gap hp hq positive mean first second observed tick

/-- Let `bound` be the least weight of a walk of observed pairs between the two phases of a step,
where the two initial phases are one vertex. For every mean charge `(d + extra) / d` the greatest
gap at this step is at least the smaller of `extra` and `bound`, and it is at most `bound`. -/
theorem greatest_gap_between_excess_and_bound {p q : Omega.Nat}
    (hp : Omega.Nat.lt Omega.Nat.zero p) (hq : Omega.Nat.lt Omega.Nat.zero q) {d : Omega.Nat}
    (positive : Omega.Nat.lt Omega.Nat.zero d) (first : Omega.Arithmetic.Dvd d p)
    (second : Omega.Arithmetic.Dvd d q) (observed : Omega.Nat → Omega.Nat) (tick : Omega.Nat) :
    Omega.Exists (fun bound : Omega.Nat =>
      Omega.And
        (WeightedWalk (WeightedOriginEdge p q hp hq observed)
          (commonOriginPhase p q hp (leftAt p q hp tick)) bound
          (commonOriginPhase p q hp (rightAt p q hq tick)))
        (Omega.And
          (∀ n, WeightedWalk (WeightedOriginEdge p q hp hq observed)
            (commonOriginPhase p q hp (leftAt p q hp tick)) n
            (commonOriginPhase p q hp (rightAt p q hq tick)) → Omega.Nat.le bound n)
          (∀ extra : Omega.Nat, Omega.Exists (fun gap : Omega.Nat =>
            Omega.And
              (IsGreatestGap p q d (d.add extra) observed tick (Omega.Int.ofNat gap))
              (Omega.And (Omega.Nat.le (Omega.Nat.min extra bound) gap)
                (Omega.Nat.le gap bound)))))) :=
  (fixed_rate_clock_gap_saturates_at_fractional_threshold p q hp hq d positive first second
    observed tick).elim (fun bound least => Omega.Exists.intro bound
      (Omega.And.intro least.left (Omega.And.intro least.right.left (fun extra =>
        (least.right.right extra).elim (fun gap walk => Omega.Exists.intro gap
          (Omega.And.intro
            ((greatest_gap_iff hp hq positive (Omega.Nat.le_add_right d extra) first second
              observed tick gap).mpr (Omega.And.intro walk.left walk.right.left))
            walk.right.right))))))

end D5.S3.ObserverMemory.Algorithms.ArchiveClock.PrescribedMeanGap
