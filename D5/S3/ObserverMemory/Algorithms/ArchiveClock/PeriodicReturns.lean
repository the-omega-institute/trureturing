/- GID: D5/S3/ObserverMemory/Algorithms/ArchiveClock/PeriodicReturns
   generality: G
   mirror-B: D5/B/S3/ObserverMemory/Algorithms/ArchiveClock/PeriodicReturns
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Finite criteria for a uniform clock estimate when the state sequences from the starts become periodic. -/

module
prelude
public import OmegaMath.Computability.ArchivePeriod.MatchingWords
public import OmegaMath.Computability.ArchivePeriod.OneAction

/-! Uniform clock estimates for state sequences that become periodic.

The next state depends only on the state, while the reading and the integer cost of a step may
depend on the state and on the action. All steps are legal. An archive lists the actions with their
readings. An integer estimate has the uniform radius `r` when, for every archive, it is within `r`
of the cost of every replay of the archive from a listed start.

A word of actions matches for two starts when it gives the same readings from both. `wordGap` is
its cost from the first start minus its cost from the second. With one action and a constant reading
every two replays of the same length share their archive, and `clockPrefixGap` is the difference of
their costs after a given number of steps. The theorems apply proofs from
`Omega.Computability.ArchivePeriod` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.ObserverMemory.Algorithms.ArchiveClock.PeriodicReturns

open Omega.Computability (HasUniformArchiveDecoder ForArchiveStartPairs archiveStartAt)
open Omega.Computability.ArchivePeriod
open Omega.FiniteOrbit (orbit)

universe u v w

/-- Let the state sequences from two starts both return to their starts after `period` steps, with
`period` positive. An estimate with the uniform radius `r` for the two starts exists exactly when
matching words of length `period` have equal costs and the costs of shorter matching words differ by
at most `2 * r`. -/
theorem radius_iff_matching_word_costs {S : Type u} {A : Type v} {R : Type w} [Omega.DecidableEq R]
    (next : S → S) (reading : S → A → R) (cost : S → A → Omega.Int) {left right : S}
    {period : Omega.Nat} (r : Omega.Nat) (positive : Omega.Nat.lt Omega.Nat.zero period)
    (backLeft : Omega.Eq (orbit next left period) left)
    (backRight : Omega.Eq (orbit next right period) right) :
    Omega.Iff
      (HasUniformArchiveDecoder (matchingStep next reading) cost equalReading
        (Omega.List.cons left (Omega.List.cons right Omega.List.nil)) r)
      (Omega.And
        (∀ word : Omega.List A, Omega.Eq word.length period →
          compatible next reading word left right →
            Omega.Eq (wordGap next cost word left right) Omega.Int.zero)
        (∀ word : Omega.List A, Omega.Nat.lt word.length period →
          compatible next reading word left right →
            Omega.And
              ((Omega.Int.ofNat (r.add r)).neg.le (wordGap next cost word left right))
              ((wordGap next cost word left right).le (Omega.Int.ofNat (r.add r))))) :=
  decoder_iff_period_word_bounds next reading cost r positive backLeft backRight

/-- The same criterion through computed extremes. For every pair of states let `choose` return two
actions with equal readings and with the least and the greatest cost difference, or report that no
action has equal readings. Then `matchingExtrema` returns the least and the greatest cost difference
of the matching words of a given length, or reports that no word of this length matches. If both
state sequences return after `period` steps, an estimate with the uniform radius `r` exists exactly
when the extremes for the length `period` are zero and those for shorter lengths lie between
`-2 * r` and `2 * r`; lengths without a matching word impose no condition. -/
theorem radius_iff_computed_extremes {S : Type u} {A : Type v} {R : Type w} [Omega.DecidableEq R]
    (next : S → S) (reading : S → A → R) (cost : S → A → Omega.Int)
    (choose : S → S → Omega.Option (Omega.PProd A A))
    (certified : CertifiesChoices reading cost choose) :
    Omega.And
      (∀ (ticks : Omega.Nat) (left right : S), ExtremaSpec next reading cost ticks left right
        (matchingExtrema next cost choose ticks left right))
      (∀ (left right : S) (period r : Omega.Nat), Omega.Nat.lt Omega.Nat.zero period →
        Omega.Eq (orbit next left period) left → Omega.Eq (orbit next right period) right →
        Omega.Iff
          (HasUniformArchiveDecoder (matchingStep next reading) cost equalReading
            (Omega.List.cons left (Omega.List.cons right Omega.List.nil)) r)
          (Omega.And
            (fitsExtrema Omega.Int.zero (matchingExtrema next cost choose period left right))
            (∀ ticks, Omega.Nat.lt ticks period → fitsExtrema (Omega.Int.ofNat (r.add r))
              (matchingExtrema next cost choose ticks left right)))) :=
  Omega.And.intro (matchingExtrema_correct next reading cost choose certified)
    (decoder_iff_period_extrema next reading cost choose certified)

/-- One action with a constant reading. For every listed start `x` let the state sequence repeat
after `tail x` steps with the positive period `period x`. An estimate with the uniform radius
`radius` exists exactly when every two listed starts satisfy the following two conditions. Their
cost difference is the same after the larger tail and after the larger tail plus the least common
multiple of the two periods, and it lies between `-2 * radius` and `2 * radius` at all earlier
steps. -/
theorem radius_iff_joint_period_gaps {S : Type u} (step : S → S) (charge : S → Omega.Int)
    (starts : Omega.List S) (tail period : S → Omega.Nat)
    (positive : ∀ i x, Omega.Eq (archiveStartAt starts i) (Omega.Option.some x) →
      Omega.Nat.lt Omega.Nat.zero (period x))
    (returns : ∀ i x, Omega.Eq (archiveStartAt starts i) (Omega.Option.some x) →
      Omega.Eq (orbit step x ((tail x).add (period x))) (orbit step x (tail x)))
    (radius : Omega.Nat) :
    Omega.Iff
      (HasUniformArchiveDecoder (oneActionStep step) (oneActionCost charge) matchesUnit starts
        radius)
      (ForArchiveStartPairs starts (fun x y =>
        let jointTail := Omega.Nat.max (tail x) (tail y)
        let jointPeriod := Omega.Arithmetic.lcm (period x) (period y)
        let cap : Omega.Int := Omega.Int.ofNat (radius.add radius)
        let gap := clockPrefixGap step charge x y
        Omega.And (Omega.Eq (gap (jointTail.add jointPeriod)) (gap jointTail))
          (∀ n, Omega.Nat.lt n (jointTail.add jointPeriod) →
            Omega.And (cap.neg.le (gap n)) ((gap n).le cap)))) :=
  oneActionUniformRadius_iff_joint_window step charge starts tail period positive returns radius

end D5.S3.ObserverMemory.Algorithms.ArchiveClock.PeriodicReturns
