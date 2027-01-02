/- GID: D5/S3/Analysis/IntervalStreams/EffectiveIntervalMachines
   generality: G
   mirror-B: D5/B/S3/Analysis/IntervalStreams/EffectiveIntervalMachines
   mirror-E: none(waiver:exact-symbolic-proof)
   anchors: []
   utility: none
   digest: Interval machines with coded states and a computable step read out exactly the computable interval streams and are closed under arithmetic and polynomials, and a search reaches the rate 2^-k without a given modulus. -/

module
prelude
public import OmegaMath.Computability.IntervalMachine.EffectiveRoots

/-! Interval machines whose states have a coding and whose step is computable.

`C` is any class of functions on the natural numbers that is closed under recursion, for example the
primitive recursive or the recursive functions. `IsEffective C M` says that the states of `M` have
a coding for which the step, which returns an interval with rational endpoints and the next state,
is computable in `C`, and that the intervals are ordered, nested and at most `2^-k` wide at step
`k`. `Overlap M N` says that the intervals of both machines meet at every step.

`add M N` starts both machines one step later and adds the intervals. `mul s t M N` starts them
`t + 1` and `s + 1` steps later and multiplies. `inv n t M` starts `max n (2t)` steps later and
inverts. `polynomial p M` starts `evaluationLevel p M` steps later and evaluates `p` on the
intervals by Horner's rule. Here `p` is a polynomial, given by the list of its rational coefficients
with the constant coefficient first.

The theorems apply proofs from `Omega.IntervalMachine` of OmegaMath.
-/

noncomputable section

@[expose] public section

universe u v

namespace D5.S3.Analysis.IntervalStreams.EffectiveIntervalMachines

open Omega Omega.Computability Omega.IntervalMachine
open Omega.FiniteRatio (Le dyadic twoPow)
open Omega.RatioInterval.Sequence (sample shift)

/-- A sequence of rational intervals is the readout of an effective interval machine exactly when
it is computable as a function of the index, ordered, nested and at most `2^-k` wide at level
`k`. -/
theorem effective_streams_iff {C : (Omega.Nat → Omega.Nat) → Prop} (closed : RecursionClosed C)
    (I : Omega.Nat → RatioInterval) :
    Omega.Iff
      (Omega.Exists (fun S : Type => Omega.Exists (fun M : Machine RatioInterval S =>
        Omega.And (IsEffective C M) (M.Reads I))))
      (Omega.And (Computable C Coding.nat Coding.interval I)
        (RatioInterval.Sequence.IsDyadic I)) :=
  exists_isEffective_reads_iff closed I

/-- Effective interval machines are closed under arithmetic. The machines of the rational constants
are effective, and so are the negative, the sum and the product of effective machines. The exponents
of the product may be read off the first intervals, or be any `s` and `t` such that the interval of
`M` at step `t + 1` has magnitude at most `2^s` and that of `N` at step `s + 1` at most `2^t`. -/
theorem effective_arithmetic {C : (Omega.Nat → Omega.Nat) → Prop} (closed : RecursionClosed C) :
    Omega.And
      (∀ r : FiniteRatio, IsEffective C (Machine.ofStream (RatioInterval.Sequence.const r)))
      (∀ {S : Type u} {T : Type v} {M : Machine RatioInterval S} {N : Machine RatioInterval T},
        IsEffective C M → IsEffective C N →
          Omega.And (Omega.And (IsEffective C (neg M)) (IsEffective C (add M N)))
            (Omega.And (IsEffective C (mul (magnitudeLevel M) (magnitudeLevel N) M N))
              (∀ s t,
                (∀ I, Omega.Eq (M.readout t.succ) (Omega.Option.some I) →
                  Le I.magnitude (twoPow s)) →
                (∀ J, Omega.Eq (N.readout s.succ) (Omega.Option.some J) →
                  Le J.magnitude (twoPow t)) →
                IsEffective C (mul s t M N)))) :=
  Omega.And.intro (fun r => isEffective_const closed r)
    (fun hM hN => Omega.And.intro
      (Omega.And.intro (isEffective_neg closed hM) (isEffective_add closed hM hN))
      (Omega.And.intro (isEffective_mul_magnitudeLevel closed hM hN)
        (fun _ _ hs ht => isEffective_mul closed hM hN hs ht)))

/-- Values of polynomials. Let `p` be a polynomial with rational coefficients. If `M` is an
effective interval machine, so is the machine with the values of `p` at `M`. If a machine `M` reads
out the intervals `I`, this machine reads out at step `k` the interval value of `p` at `I (k + s)`,
where `s` is the computed number `evaluationLevel p M`. -/
theorem effective_polynomial {C : (Omega.Nat → Omega.Nat) → Prop} (closed : RecursionClosed C)
    (p : Omega.List FiniteRatio) {S : Type u} {M : Machine RatioInterval S} :
    Omega.And (IsEffective C M → IsEffective C (polynomial p M))
      (∀ {I : Omega.Nat → RatioInterval}, M.Reads I → (polynomial p M).Reads
        (sample (shift (evaluationLevel p M)) (RatioPolynomial.evaluate p I))) :=
  Omega.And.intro (fun hM => isEffective_polynomial closed p hM)
    (fun reads => reads_polynomial p reads)

/-- Every effective number that is visibly different from zero has an effective inverse. If the
interval of an effective machine `M` at some step does not contain zero, an effective machine on the
same states has a product with `M` that overlaps `[1, 1]` at every step, for all exponents of the
product. If that interval lies at distance at least `2^-t` from zero, `inv n t M` is such a
machine. -/
theorem effective_inverse {C : (Omega.Nat → Omega.Nat) → Prop} (closed : RecursionClosed C)
    {S : Type u} {M : Machine RatioInterval S} (hM : IsEffective C M) (n : Omega.Nat) :
    Omega.And
      ((∀ I, Omega.Eq (M.readout n) (Omega.Option.some I) → RatioInterval.AvoidsZero I) →
        Omega.Exists (fun N : Machine RatioInterval S => Omega.And (IsEffective C N)
          (∀ s u, Overlap (mul s u M N)
            (Machine.ofStream (RatioInterval.Sequence.const FiniteRatio.one)))))
      (∀ t, FarFromZero n t M → Omega.And (IsEffective C (inv n t M))
        (∀ s u, Overlap (mul s u M (inv n t M))
          (Machine.ofStream (RatioInterval.Sequence.const FiniteRatio.one)))) :=
  Omega.And.intro (fun away => exists_isEffective_inverse closed hM away)
    (fun _ far => Omega.And.intro (isEffective_inv closed hM far) (overlap_mul_inv hM.right far))

/-- A search replaces a given modulus. Let `C` be closed under recursion and search, as the
recursive functions are. Let `M` be a machine with coded states and a computable step that reads
out the ordered nested intervals `I`, and let their widths become at most `2^-k` for every `k`. Then
some `f` in `C` gives steps at which `M` is an effective interval machine, and what is read there
overlaps `M` at every step. -/
theorem effective_rate_by_search {C : (Omega.Nat → Omega.Nat) → Prop} (closed : SearchClosed C)
    {S : Type u} {M : Machine RatioInterval S} {I : Omega.Nat → RatioInterval}
    (effective : M.Effective C Coding.interval) (reads : M.Reads I)
    (ordered : RatioInterval.Sequence.Ordered I) (nested : RatioInterval.Sequence.Nested I)
    (small : ∀ k, Omega.Exists (fun n => Le (I n).width.abs (dyadic k))) :
    Omega.Exists (fun f : Omega.Nat → Omega.Nat => Omega.And (C f)
      (Omega.And (IsEffective C (Machine.resample f M)) (Overlap (Machine.resample f M) M))) :=
  exists_isEffective_resample closed effective reads ordered nested small

end D5.S3.Analysis.IntervalStreams.EffectiveIntervalMachines
