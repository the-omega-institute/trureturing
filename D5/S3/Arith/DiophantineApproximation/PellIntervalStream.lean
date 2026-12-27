/- GID: D5/S3/Arith/DiophantineApproximation/PellIntervalStream
   generality: I
   mirror-B: D5/B/S3/Arith/DiophantineApproximation/PellIntervalStream
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Widths of the Pell intervals around √2, a level by which each rational has left, the square. -/

module
prelude
public import OmegaMath.Arithmetic.RatioInterval.Sequence.Pell

/-! The nested intervals between consecutive fractions `p_k / q_k` of the powers of `1 + √2`.

The denominators are `q_0 = 1, q_1 = 2, q_2 = 5, …`. The theorems apply proofs from
`Omega.RatioInterval.Pell` of OmegaMath.
-/

noncomputable section

@[expose] public section

namespace D5.S3.Arith.DiophantineApproximation.PellIntervalStream

open Omega Omega.RatioInterval
open Omega.FiniteRatio (Le Equivalent natDiv)
open Omega.RatioInterval.Pell (pell denominator square)
open Omega.RatioInterval.Sequence (IsDyadic DyadicRate)

/-- The Pell intervals are ordered and nested with widths of at most `2^-k`, and the width at level
`k` is exactly `1 / (q_k q_(k+1))`. -/
theorem dyadic_with_exact_widths :
    Omega.And (IsDyadic pell)
      (∀ k : Omega.Nat, Equivalent (pell k).width
        (natDiv Omega.Nat.one ((denominator k).mul (denominator k.succ)))) :=
  Omega.And.intro Pell.isDyadic_pell Pell.width_pell

/-- The width at level `k` is at most `1 / (2 · 5^k)`, and at level `k + 1` it is at least
`1 / (10 · 6^k)`. Each bound is attained exactly for `k ≤ 1`. -/
theorem width_bounds (k : Omega.Nat) :
    let two := Omega.Nat.one.succ
    let five := two.succ.succ.succ
    let upper := natDiv Omega.Nat.one (two.mul (five.pow k))
    let lower := natDiv Omega.Nat.one ((two.mul five).mul (five.succ.pow k))
    Omega.And
      (Omega.And (Le (pell k).width upper)
        (Omega.Iff (Equivalent (pell k).width upper) (Omega.Nat.le k Omega.Nat.one)))
      (Omega.And (Le lower (pell k.succ).width)
        (Omega.Iff (Equivalent lower (pell k.succ).width) (Omega.Nat.le k Omega.Nat.one))) :=
  Omega.And.intro (Pell.width_pell_le k) (Pell.le_width_pell k)

/-- Every fraction has left the Pell intervals by a level that can be computed from its denominator
`n`. It is outside level `k` when `n < q_k`, when `n ≤ k`, and when `3 n² < 2 · 5^k`. -/
theorem rational_leaves (r : FiniteRatio) (k : Omega.Nat) :
    let n := r.denPred.succ
    let two := Omega.Nat.one.succ
    Omega.And (Omega.Nat.lt n (denominator k) → Omega.Not (Mem r (pell k)))
      (Omega.And (Omega.Nat.le n k → Omega.Not (Mem r (pell k)))
        (Omega.Nat.lt (two.succ.mul (n.mul n)) (two.mul (two.succ.succ.succ.pow k)) →
          Omega.Not (Mem r (pell k)))) :=
  Omega.And.intro (fun l => Pell.not_mem_pell l)
    (Omega.And.intro (fun l => Pell.not_mem_pell_of_le l) (fun l => Pell.not_mem_pell_of_power l))

/-- Level `k` of `square` is the interval between the squares of the endpoints of the Pell interval
at level `k + 1`. These intervals are ordered and nested with widths of at most `2^-k`, in fact at
most `3 / (10 · 5^k)`, and all contain 2. The shift by one level is needed: without it the
interval at level 0 has width 5/4. -/
theorem square_meets_two :
    let two := Omega.Nat.one.succ
    let five := two.succ.succ.succ
    Omega.And (IsDyadic square)
      (Omega.And
        (∀ k : Omega.Nat,
          Omega.And
            (RatioInterval.Same (square k)
              ⟨(pell k.succ).lower.mul (pell k.succ).lower,
                (pell k.succ).upper.mul (pell k.succ).upper⟩)
            (Le (square k).width.abs (natDiv two.succ ((two.mul five).mul (five.pow k)))))
        (Omega.And
          (Sequence.Overlap square (Sequence.const (FiniteRatio.ofInt (Omega.Int.ofNat two))))
          (Omega.Not (DyadicRate (Sequence.mul pell pell))))) :=
  Omega.And.intro Pell.isDyadic_square
    (Omega.And.intro
      (fun k => Omega.And.intro (Pell.square_same k) (Pell.abs_width_square_le k))
      (Omega.And.intro Pell.overlap_square Pell.square_needs_shift))

end D5.S3.Arith.DiophantineApproximation.PellIntervalStream
