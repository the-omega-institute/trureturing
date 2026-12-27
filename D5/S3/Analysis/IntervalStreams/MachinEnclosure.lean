/- GID: D5/S3/Analysis/IntervalStreams/MachinEnclosure
   generality: I
   mirror-B: D5/B/S3/Analysis/IntervalStreams/MachinEnclosure
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: The rational intervals between consecutive partial sums of the Machin combination have an explicit width, are strictly nested, shrink by more than a factor of twenty-five at every step, and are shorter than any given positive rational number from a computable index on. -/

module
prelude
public import OmegaMath.Arithmetic.Machin.Enclosure

/-! Rational intervals from the partial sums of `16 arctan(1/5) - 4 arctan(1/239)`.

Let `A M` be the sum of `(-1)^k x^(2k+1) / (2k+1)` over `k` below `M` for `x = 1/5`, and `B M` the
same sum for `x = 1/239`. The interval `machinEnclosure M` has the lower endpoint
`16 min(A M, A (M+1)) - 4 max(B M, B (M+1))` and the upper endpoint
`16 max(A M, A (M+1)) - 4 min(B M, B (M+1))`. All values are exact finite ratios. The theorems hold
from `M = 0` on. They do not mention the number π, and they do not say to which real number the
intervals shrink.

The theorems apply proofs from `Omega.Arithmetic.Machin` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Analysis.IntervalStreams.MachinEnclosure

open Omega Omega.Arithmetic.Machin
open Omega.Arithmetic.MachinNumerals (five n239)

/-- The width of the interval at `M` is `16 / (5^(2M+1) (2M+1)) + 4 / (239^(2M+1) (2M+1))`. -/
theorem machin_width (M : Omega.Nat) :
    FiniteRatio.Equivalent (machinEnclosure M).width
      (((natural sixteen).mul (natural ((five.pow (oddNumber M)).mul (oddNumber M))).inv).add
        ((natural four).mul (natural ((n239.pow (oddNumber M)).mul (oddNumber M))).inv)) :=
  machinEnclosure_width M

/-- The intervals `[L M, U M]` are strictly nested: `L M < L (M+1) < U (M+1) < U M`. -/
theorem machin_strictly_nested (M : Omega.Nat) :
    Omega.And (FiniteRatio.Lt (machinEnclosure M).lower (machinEnclosure M.succ).lower)
      (Omega.And
        (FiniteRatio.Lt (machinEnclosure M.succ).lower (machinEnclosure M.succ).upper)
        (FiniteRatio.Lt (machinEnclosure M.succ).upper (machinEnclosure M).upper)) :=
  machinEnclosure_strict M

/-- Every step makes the width less than one twenty-fifth of what it was. -/
theorem machin_width_ratio (M : Omega.Nat) :
    FiniteRatio.Lt (machinEnclosure M.succ).width
      ((natural (five.mul five)).inv.mul (machinEnclosure M).width) :=
  machinEnclosure_width_succ_lt M

/-- For every positive rational `ε`, all widths from the computed index `machinPrecision ε` on are
below `ε`. For `ε = a / b` this index is `log₂(4b / a) / 4 + 1` with division of natural numbers. -/
theorem machin_width_below (ε : FiniteRatio) (positive : FiniteRatio.Lt FiniteRatio.zero ε)
    (M : Omega.Nat) (index : Omega.Nat.le (machinPrecision ε) M) :
    FiniteRatio.Lt (machinEnclosure M).width ε :=
  machinEnclosure_precision ε positive M index

end D5.S3.Analysis.IntervalStreams.MachinEnclosure
