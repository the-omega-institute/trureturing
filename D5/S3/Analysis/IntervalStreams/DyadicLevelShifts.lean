/- GID: D5/S3/Analysis/IntervalStreams/DyadicLevelShifts
   generality: G
   mirror-B: D5/B/S3/Analysis/IntervalStreams/DyadicLevelShifts
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Sharp level shifts keep sums, products and inverses at interval widths up to 2^-k. -/

module
prelude
public import OmegaMath.Arithmetic.RatioInterval.Sequence.Shifts

/-! Ordered nested sequences of closed intervals of exact ratios whose width at level `k` has
absolute value at most `2^-k`, called dyadic below.

A stream is given here by its sequence of intervals. The levelwise operations are those of
`D5/S3/Analysis/IntervalStreams/RationalArithmetic` and `RationalInverse`, and `sample f I` has
level `f k` of `I` as its level `k`. Every theorem applies proofs from
`Omega.RatioInterval.Sequence` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Analysis.IntervalStreams.DyadicLevelShifts

open Omega Omega.RatioInterval
open Omega.FiniteRatio (Le Lt zero dyadic twoPow)
open Omega.RatioInterval.Sequence (IsDyadic DyadicRate sample shift shrinking below above
  inverseLevel magnitudeLevel gapLevel)

/-- Every ordered nested sequence that has, for every `k`, a level with a width of absolute value at
most `2^-k` becomes dyadic by sampling. If `f k` is such a level, then level `k` of the new sequence
is the level `max (f 0, …, f k)` of the old one. The chosen levels may come in any order. -/
theorem sampling_reaches_dyadic_rate {I : Omega.Nat → RatioInterval} {f : Omega.Nat → Omega.Nat}
    (ordered : Sequence.Ordered I) (nested : Sequence.Nested I)
    (narrow : ∀ k, Le (I (f k)).width.abs (dyadic k)) :
    IsDyadic (sample (Omega.Arithmetic.runningMax f) I) :=
  Sequence.isDyadic_sample_runningMax ordered nested narrow

/-- Nested sequences that overlap level by level still overlap when each of them is sampled at
levels of its own, whatever these levels are. In particular the level shifts below keep
overlapping sequences overlapping. -/
theorem overlap_after_sampling {I J : Omega.Nat → RatioInterval} (hI : Sequence.Nested I)
    (hJ : Sequence.Nested J) (h : Sequence.Overlap I J) (f g : Omega.Nat → Omega.Nat) :
    Sequence.Overlap (sample f I) (sample g J) :=
  Sequence.overlap_sample hI hJ h f g

/-- A function `μ` from positive ratios to levels is a modulus of every sequence with widths of
absolute value at most `2^-k` exactly when `2^-(μ ε) ≤ ε` for every positive `ε`. The function that
sends `ε` to the predecessor of its denominator is one. -/
theorem dyadic_rate_moduli :
    Omega.And
      (∀ μ : FiniteRatio → Omega.Nat,
        Omega.Iff (∀ I : Omega.Nat → RatioInterval, DyadicRate I → Sequence.Modulus μ I)
          (∀ ε, Lt zero ε → Le (dyadic (μ ε)) ε))
      (∀ I : Omega.Nat → RatioInterval, DyadicRate I →
        Sequence.Modulus (fun ε => ε.denPred) I) :=
  Omega.And.intro (fun _ => Sequence.modulus_of_dyadicRate_iff)
    (fun _ h => Sequence.modulus_of_dyadicRate h)

/-- Constants and reflections of dyadic sequences are dyadic, and the sum of two dyadic sequences
is dyadic when both are read one level later. The shift cannot be omitted for either summand: for
the dyadic sequence `[0, 2^-k]` added to itself, a summand read at a level `m ≤ k` makes the sum
wider than `2^-k`, whatever level `n` of the other one is used. -/
theorem sum_level_shift :
    Omega.And (∀ c : FiniteRatio, IsDyadic (Sequence.const c))
      (Omega.And (∀ I : Omega.Nat → RatioInterval, IsDyadic I → IsDyadic (Sequence.neg I))
        (Omega.And
          (∀ I J : Omega.Nat → RatioInterval, IsDyadic I → IsDyadic J →
            IsDyadic (Sequence.add (sample (shift Omega.Nat.one) I)
              (sample (shift Omega.Nat.one) J)))
          (Omega.And (IsDyadic shrinking)
            (∀ k m n : Omega.Nat, Omega.Nat.le m k →
              Omega.And (Lt (dyadic k) (RatioInterval.add (shrinking m) (shrinking n)).width)
                (Lt (dyadic k) (RatioInterval.add (shrinking n) (shrinking m)).width))))) :=
  Omega.And.intro Sequence.isDyadic_const
    (Omega.And.intro (fun _ h => Sequence.isDyadic_neg h)
      (Omega.And.intro (fun _ _ hI hJ => Sequence.isDyadic_add hI hJ)
        (Omega.And.intro Sequence.isDyadic_shrinking
          (fun _ _ n l => Sequence.add_shrinking_early_too_wide l n))))

/-- The product of two dyadic sequences. If the magnitude of `I` is at most `2^s` at level `t + 1`
and that of `J` is at most `2^t` at level `s + 1`, then level `k + t + 1` of `I` times level
`k + s + 1` of `J` gives a dyadic sequence. Such exponents can always be read off the first
intervals. -/
theorem product_level_shift {I J : Omega.Nat → RatioInterval} (hI : IsDyadic I)
    (hJ : IsDyadic J) :
    Omega.And
      (∀ s t : Omega.Nat, Le (I t.succ).magnitude (twoPow s) →
        Le (J s.succ).magnitude (twoPow t) →
        IsDyadic (Sequence.mul (sample (shift t.succ) I) (sample (shift s.succ) J)))
      (IsDyadic (Sequence.mul (sample (shift (magnitudeLevel J).succ) I)
        (sample (shift (magnitudeLevel I).succ) J))) :=
  Omega.And.intro (fun _ _ hs ht => Sequence.isDyadic_mul hI hJ hs ht)
    (Sequence.isDyadic_mul_magnitudeLevel hI hJ)

/-- The shifts of the product cannot be made smaller for any exponents. The dyadic sequences
`[2^s - 2^-j, 2^s]` and `[2^t - 2^-j, 2^t]` have magnitudes of at most `2^s` and `2^t`. Unless
`k = s = t = 0`, a level `m ≤ k + t` of the first factor makes the product wider than `2^-k`,
whatever level `n` of the second is used, and so does a level `m ≤ k + s` of the second factor. -/
theorem product_shift_sharp (s t : Omega.Nat) :
    Omega.And (Omega.And (IsDyadic (below s)) (∀ j, Le (below s j).magnitude (twoPow s)))
      (∀ k m n : Omega.Nat, Omega.Nat.lt Omega.Nat.zero (shift t (shift s k)) →
        Omega.And
          (Omega.Nat.le m (shift t k) →
            Lt (dyadic k) (RatioInterval.mul (below s m) (below t n)).width)
          (Omega.Nat.le m (shift s k) →
            Lt (dyadic k) (RatioInterval.mul (below s n) (below t m)).width)) :=
  Omega.And.intro
    (Omega.And.intro (Sequence.isDyadic_below s) (Sequence.magnitude_below_le s))
    (fun _ m n h => Sequence.mul_below_early_too_wide h m n)

/-- The inverse of a dyadic sequence. If level `N` lies at distance at least `2^-t` on one side of
zero, the inverse of level `max N (k + 2 t)` avoids zero and is dyadic. If level `N` merely avoids
zero, such a `t` can be read off that interval. -/
theorem inverse_level_shift {I : Omega.Nat → RatioInterval} (hI : IsDyadic I) (N : Omega.Nat) :
    Omega.And
      (∀ t : Omega.Nat,
        Omega.Or (Le (dyadic t) (I N).lower) (Le (I N).upper (dyadic t).neg) →
        Omega.And (Sequence.AvoidsZero (Sequence.inv (sample (inverseLevel N t) I)))
          (IsDyadic (Sequence.inv (sample (inverseLevel N t) I))))
      (RatioInterval.AvoidsZero (I N) →
        Omega.And
          (Sequence.AvoidsZero (Sequence.inv (sample (inverseLevel N (gapLevel (I N))) I)))
          (IsDyadic (Sequence.inv (sample (inverseLevel N (gapLevel (I N))) I)))) :=
  Omega.And.intro (fun _ far => Sequence.isDyadic_inv hI far)
    (fun h => Sequence.isDyadic_inv_gapLevel hI h)

/-- The shift by `2 t` of the inverse cannot be made smaller when `k + t ≥ 2`. The dyadic sequence
`[2^-t, 2^-t + 2^-j]` has distance `2^-t` from zero at every level, and the inverse of each level
`m < k + 2 t`, that is, of each level before `inverseLevel 0 t k`, is wider than `2^-k`. -/
theorem inverse_shift_sharp (t : Omega.Nat) :
    Omega.And (IsDyadic (above t))
      (∀ k m : Omega.Nat, Omega.Nat.le Omega.Nat.one.succ (shift t k) →
        Omega.Nat.lt m (inverseLevel Omega.Nat.zero t k) →
        Lt (dyadic k) (RatioInterval.inv (above t m)).width) :=
  Omega.And.intro (Sequence.isDyadic_above t)
    (fun _ _ h l => Sequence.inv_above_too_wide h
      (Omega.Nat.lt_of_lt_of_le l
        (Omega.Nat.max_le.mpr (Omega.And.intro (Omega.Nat.zero_le _) (Omega.Nat.le_refl _)))))

end D5.S3.Analysis.IntervalStreams.DyadicLevelShifts
