/- GID: D5/S3/ObserverMemory/Algorithms/ArchiveClock/GapSaturation
   generality: G
   mirror-B: D5/B/S3/ObserverMemory/Algorithms/ArchiveClock/GapSaturation
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: The least common mean at which the greatest cost difference of two periodic clocks reaches the bound given by the observations, in both directions. -/

module
prelude
public import OmegaMath.Computability.ArchivePeriod.GcdSaturation
public import OmegaMath.Computability.ArchivePeriod.GreatestGap

/-! The mean charge at which two periodic clocks reach the bound of their observations.

The clocks are those of `PrescribedMeanGap`: positive integer charges, the periods `p` and `q`, a
common mean charge with a denominator `d` that divides both periods, and tolerances `observed k` for
the difference of the accumulated charges at the steps `k` below `p + q - gcd p q`.
`IsGreatestGap p q d t observed k g` says that `g` is the greatest value, over all these pairs of
clocks with states in the lowest universe and with the mean `t / d`, of the charge of the clock of
period `p` after `k` steps minus that of the clock of period `q`. Exchanging `p` and `q` gives the
other direction.

In `ObservationOnlyEdge` the two phases observed at the step `k` are joined in both directions with
the weight `observed k`, and the two initial phases are joined with the weight zero. `RingEdge`
leads from every phase to its predecessor. A `CountedWalk` uses both kinds of edges and records the
number of its steps along `RingEdge` and the total weight of its other edges. The theorems apply
proofs from `Omega.Computability.ArchivePeriod` of OmegaMath.
-/

public section

namespace D5.S3.ObserverMemory.Algorithms.ArchiveClock.GapSaturation

open Omega.Computability.ArchivePeriod

/-- The observations give one bound for both directions, the least weight of a walk of observations
between the two phases of a step. For every mean charge `(d + extra) / d` no admissible pair of
clocks has a difference of larger absolute value at this step. The greatest value of the first clock
minus the second equals the bound exactly when `toLeft ≤ extra`, and the greatest value of the
second clock minus the first equals the bound exactly when `toRight ≤ extra`. Both hold when
`bound ≤ (gcd p q / d) * extra`. The theorem does not say that the two
thresholds are equal. -/
theorem thresholds_in_both_directions (p q : Omega.Nat) (hp : Omega.Nat.lt Omega.Nat.zero p)
    (hq : Omega.Nat.lt Omega.Nat.zero q) (d : Omega.Nat)
    (positive : Omega.Nat.lt Omega.Nat.zero d) (first : Omega.Arithmetic.Dvd d p)
    (second : Omega.Arithmetic.Dvd d q) (observed : Omega.Nat → Omega.Nat) (tick : Omega.Nat) :
    Omega.Exists (fun bound : Omega.Nat => Omega.Exists (fun toLeft : Omega.Nat =>
      Omega.Exists (fun toRight : Omega.Nat =>
        Omega.And
          (WeightedWalk (ObservationOnlyEdge p q hp hq observed) (rightAt p q hq tick) bound
            (leftAt p q hp tick))
        (Omega.And
          (∀ n, WeightedWalk (ObservationOnlyEdge p q hp hq observed) (rightAt p q hq tick) n
            (leftAt p q hp tick) → Omega.Nat.le bound n)
        (Omega.And
          (∀ extra, Omega.Nat.le bound ((Omega.Nat.div (Omega.Nat.gcd p q) d).mul extra) →
            Omega.And (Omega.Nat.le toLeft extra) (Omega.Nat.le toRight extra))
          (∀ extra, Omega.And
            (∀ (S : Type) (step : S → S) (charge : S → Omega.Int) (l r : S),
              AdmissibleClocks p q d (d.add extra) observed step charge l r →
              Omega.Nat.le (clockPrefixGap step charge l r tick).natAbs bound)
            (Omega.And
              (Omega.Iff (Omega.Nat.le toLeft extra)
                (IsGreatestGap p q d (d.add extra) observed tick (Omega.Int.ofNat bound)))
              (Omega.Iff (Omega.Nat.le toRight extra)
                (IsGreatestGap q p d (d.add extra) observed tick
                  (Omega.Int.ofNat bound)))))))))) :=
  clock_gap_thresholds_both_directions p q hp hq d positive first second observed tick

/-- The sufficient condition `bound ≤ (gcd p q / d) * extra` cannot be weakened for any bound. Let
the periods not both be one, and let `d` divide both. For every number `bound` there are tolerances
and a step for which `d * bound` is the least weight of a walk of observations between the two
phases, where every tolerance is multiplied by `d`, and for which the greatest gap at the mean
charge `(d + extra) / d` is `bound` exactly when `bound ≤ (gcd p q / d) * extra`. -/
theorem sufficient_condition_is_sharp (p q : Omega.Nat) (hp : Omega.Nat.lt Omega.Nat.zero p)
    (hq : Omega.Nat.lt Omega.Nat.zero q) (notBothOne : Omega.Nat.lt 2 (p.add q)) (d : Omega.Nat)
    (positive : Omega.Nat.lt Omega.Nat.zero d) (first : Omega.Arithmetic.Dvd d p)
    (second : Omega.Arithmetic.Dvd d q) (bound : Omega.Nat) :
    Omega.Exists (fun observed : Omega.Nat → Omega.Nat => Omega.Exists (fun tick : Omega.Nat =>
      Omega.And
        (WeightedWalk (ObservationOnlyEdge p q hp hq (fun k => d.mul (observed k)))
          (rightAt p q hq tick) (d.mul bound) (leftAt p q hp tick))
      (Omega.And
        (∀ n, WeightedWalk (ObservationOnlyEdge p q hp hq (fun k => d.mul (observed k)))
          (rightAt p q hq tick) n (leftAt p q hp tick) → Omega.Nat.le (d.mul bound) n)
        (∀ extra : Omega.Nat, Omega.Iff
          (IsGreatestGap p q d (d.add extra) observed tick (Omega.Int.ofNat bound))
          (Omega.Nat.le bound ((Omega.Nat.div (Omega.Nat.gcd p q) d).mul extra)))))) :=
  (rationalGap_gcd_saturation_sharp p q hp hq notBothOne d positive first second bound).elim
    (fun observed h => h.elim (fun tick h => Omega.Exists.intro observed
      (Omega.Exists.intro tick (Omega.And.intro h.left (Omega.And.intro h.right.left
        (fun extra => Omega.Iff.trans
          (greatest_gap_iff hp hq positive (Omega.Nat.le_add_right d extra) first second observed
            tick bound)
          (h.right.right extra)))))))

/-- A test for the threshold that uses only the observations. For the bound of the observations at a
step there is a least excess `threshold` such that the greatest gap at the mean charge
`(d + extra) / d` equals the bound exactly when `threshold ≤ extra`. This happens exactly when the
weight of the observations on every walk between the two phases with `gcd p q * rounds` steps along
`RingEdge`, plus `(gcd p q / d) * rounds * extra`, is at least the bound. -/
theorem threshold_from_counted_walks (p q : Omega.Nat) (hp : Omega.Nat.lt Omega.Nat.zero p)
    (hq : Omega.Nat.lt Omega.Nat.zero q) (d : Omega.Nat)
    (positive : Omega.Nat.lt Omega.Nat.zero d) (first : Omega.Arithmetic.Dvd d p)
    (second : Omega.Arithmetic.Dvd d q) (observed : Omega.Nat → Omega.Nat) (tick : Omega.Nat) :
    Omega.Exists (fun bound : Omega.Nat => Omega.Exists (fun threshold : Omega.Nat =>
      Omega.And
        (WeightedWalk (ObservationOnlyEdge p q hp hq observed) (rightAt p q hq tick) bound
          (leftAt p q hp tick))
      (Omega.And
        (∀ n, WeightedWalk (ObservationOnlyEdge p q hp hq observed) (rightAt p q hq tick) n
          (leftAt p q hp tick) → Omega.Nat.le bound n)
        (∀ extra, Omega.And
          (Omega.Iff (Omega.Nat.le threshold extra)
            (IsGreatestGap p q d (d.add extra) observed tick (Omega.Int.ofNat bound)))
          (Omega.Iff (Omega.Nat.le threshold extra)
            (∀ rounds cost,
              CountedWalk (ObservationOnlyEdge p q hp hq observed) (RingEdge p q hp hq)
                (rightAt p q hq tick) ((Omega.Nat.gcd p q).mul rounds) cost
                (leftAt p q hp tick) →
              Omega.Nat.le bound
                (cost.add (((Omega.Nat.div (Omega.Nat.gcd p q) d).mul rounds).mul extra)))))))) :=
  (fixed_rate_clock_gap_threshold_exact p q hp hq d positive first second observed tick).elim
    (fun bound h => h.elim (fun threshold h => Omega.Exists.intro bound
      (Omega.Exists.intro threshold (Omega.And.intro h.left (Omega.And.intro h.right.left
        (fun extra => Omega.And.intro
          (Omega.Iff.trans (h.right.right.right extra).left
            (Omega.Iff.symm (greatest_gap_iff hp hq positive (Omega.Nat.le_add_right d extra)
              first second observed tick bound)))
          (h.right.right.right extra).right))))))

end D5.S3.ObserverMemory.Algorithms.ArchiveClock.GapSaturation
