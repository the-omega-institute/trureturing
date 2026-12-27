/- GID: D5/S3/Arith/DiophantineApproximation/QuadraticPowerWidths
   generality: G
   mirror-B: D5/B/S3/Arith/DiophantineApproximation/QuadraticPowerWidths
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Exact widths, sharp bounds and the 2^-k rate for the intervals of powers of a + b√D. -/

module
prelude
public import OmegaMath.Arithmetic.RatioInterval.Sequence.QuadraticPowers

/-! The intervals between consecutive fractions of the powers of `a + b√D`.

Write `(a + b√D)^(k+1) = p_k + q_k √D`. Level `k` of `interval D a b` runs from the smaller to the
larger of the ratios `p_k / q_k` and `p_(k+1) / q_(k+1)`. The integers `p_k` and `q_k` are those of
`D5/S3/Arith/DiophantineApproximation/QuadraticPowerIntervals`, where the products `q_k q_(k+1)`
are bounded; here the widths are statements about ratios. Throughout `a > 0` and
`c = D b² - a² > 0`. The theorems apply proofs from `Omega.RatioInterval.QuadraticPowers` of
OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Arith.DiophantineApproximation.QuadraticPowerWidths

open Omega Omega.RatioInterval
open Omega.FiniteRatio (Le Equivalent natDiv)
open Omega.Arithmetic.QuadraticPowers (approximant)
open Omega.RatioInterval.QuadraticPowers (fraction interval)
open Omega.RatioInterval.Sequence (IsDyadic)

section

variable {D a b c : Omega.Nat}
  (h : Omega.Eq ((a.mul a).add c) (D.mul (b.mul b)))
  (ha : Omega.Nat.lt Omega.Nat.zero a) (hc : Omega.Nat.lt Omega.Nat.zero c)
include h ha hc

/-- The intervals are ordered and nested. At every level `k` the width is exactly
`b c^(k+1) / (q_k q_(k+1))`, and `D` lies in the square of the interval. -/
theorem nested_with_exact_widths :
    Omega.And (Sequence.Ordered (interval D a b))
      (Omega.And (Sequence.Nested (interval D a b))
        (∀ k : Omega.Nat,
          Omega.And
            (Equivalent (interval D a b k).width
              (natDiv (b.mul (c.pow k.succ))
                ((approximant D a b k).denominator.mul (approximant D a b k.succ).denominator)))
            (RatioInterval.Overlap (RatioInterval.mul (interval D a b k) (interval D a b k))
              (RatioInterval.point (FiniteRatio.ofInt (Omega.Int.ofNat D)))))) :=
  Omega.And.intro QuadraticPowers.ordered_interval
    (Omega.And.intro (QuadraticPowers.nested_interval h ha hc)
      (fun k => Omega.And.intro (QuadraticPowers.width_interval h ha hc k)
        (QuadraticPowers.overlap_square h ha hc k)))

/-- The width at level `k` is at most `(c / (2ab)) (c / (4a² + c))^k`, with equality exactly for
`k ≤ 1`. -/
theorem width_upper_bound (k : Omega.Nat) :
    let s := a.add a
    let bound := (natDiv c (s.mul b)).mul ((natDiv c ((s.mul s).add c)).pow k)
    Omega.And (Le (interval D a b k).width bound)
      (Omega.Iff (Equivalent (interval D a b k).width bound) (Omega.Nat.le k Omega.Nat.one)) :=
  QuadraticPowers.width_interval_le h ha hc k

/-- The width at level `k + 1` is at least `(c² / (2ab (4a² + c))) (c / (4a² + 2c))^k`, with
equality exactly for `k ≤ 1`. -/
theorem width_lower_bound (k : Omega.Nat) :
    let s := a.add a
    let bound := (natDiv (c.mul c) ((s.mul b).mul ((s.mul s).add c))).mul
      ((natDiv c ((s.mul s).add (c.add c))).pow k)
    Omega.And (Le bound (interval D a b k.succ).width)
      (Omega.Iff (Equivalent bound (interval D a b k.succ).width)
        (Omega.Nat.le k Omega.Nat.one)) :=
  QuadraticPowers.le_width_interval h ha hc k

/-- All widths satisfy the bound `2^-k` as soon as the first two do, that is, exactly when
`c ≤ 2ab` and `c² ≤ ab (4a² + c)`. For `D ≥ 2` the first inequality alone decides. -/
theorem dyadic_rate_iff :
    Omega.And
      (Omega.Iff (IsDyadic (interval D a b))
        (Omega.And (Omega.Nat.le c ((a.add a).mul b))
          (Omega.Nat.le (c.mul c) ((a.mul b).mul (((a.add a).mul (a.add a)).add c)))))
      (Omega.Nat.le Omega.Nat.one.succ D →
        Omega.Iff (IsDyadic (interval D a b)) (Omega.Nat.le c ((a.add a).mul b))) :=
  Omega.And.intro (QuadraticPowers.isDyadic_interval_iff_bounds h ha hc)
    (fun hD => QuadraticPowers.isDyadic_interval_iff h ha hc hD)

end

/-- Let `a > 0` and `D b² - a² = 1`. Every fraction in the interval at level `k` has denominator at
least `q_k`, and the endpoint `p_k / q_k` attains this. -/
theorem least_denominator_in_interval {D a b : Omega.Nat}
    (h : Omega.Eq ((a.mul a).add Omega.Nat.one) (D.mul (b.mul b)))
    (ha : Omega.Nat.lt Omega.Nat.zero a) (k : Omega.Nat) :
    Omega.And
      (∀ r : FiniteRatio, Mem r (interval D a b k) →
        Omega.Nat.le (approximant D a b k).denominator r.denPred.succ)
      (Mem (fraction D a b k) (interval D a b k)) :=
  Omega.And.intro (fun _ m => QuadraticPowers.denominator_le_of_mem h ha m)
    (QuadraticPowers.fraction_mem k)

end D5.S3.Arith.DiophantineApproximation.QuadraticPowerWidths
