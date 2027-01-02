# Effective machines that emit intervals

## Abstract

Machines with a computable step that emit nested rational intervals of width at most 2^-k at step k: their readouts, their arithmetic, values of polynomials, inverses away from zero and rates found by search.

A machine emits at every step an interval with rational endpoints and hands over the next state or stops. dyadic(I) says that the intervals I(k) are ordered, nested and at most 2^-k wide. overlap(M, N) says that at every step both machines have stopped or emit overlapping intervals. reads(M, I) says that M never stops and emits I(k) at step k.

The class C is a property of functions on the natural numbers. recursionClosed(C) says that it contains zero, the successor and the two components of a pair and is closed under pairing, composition and recursion, and searchClosed(C) adds least zeros. effective(C, M) says that dyadic holds for the readout of M and that the states have a coding for which the step is computable in C.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (The readouts of effective interval machines).**

$${(\forall C, I, \operatorname{recursionClosed}\left(C\right) \Rightarrow \left({(\exists M, \operatorname{effective}\left(C, M\right) \land \operatorname{reads}\left(M, I\right))} \Leftrightarrow \left(\operatorname{computable}\left(C, I\right) \land \operatorname{dyadic}\left(I\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/EffectiveIntervalMachines.effective_streams_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

computable(C, I) says that a function of C computes the code of the interval I(k) from k.

This is Omega.IntervalMachine.exists_isEffective_reads_iff.

**Theorem 1.2 (Effective machines are closed under arithmetic).**

$${(\forall C, \operatorname{recursionClosed}\left(C\right) \Rightarrow \left({(\forall r, \operatorname{effective}\left(C, \operatorname{const}\left(r\right)\right))} \land {(\forall M, N, \left(\operatorname{effective}\left(C, M\right) \land \operatorname{effective}\left(C, N\right)\right) \Rightarrow \left(\left(\left(\operatorname{effective}\left(C, \operatorname{neg}\left(M\right)\right) \land \operatorname{effective}\left(C, \operatorname{sum}\left(M, N\right)\right)\right) \land \operatorname{effective}\left(C, \operatorname{prod}\left(\operatorname{level}\left(M\right), \operatorname{level}\left(N\right), M, N\right)\right)\right) \land {(\forall s, t, \left(\operatorname{mag}\left(\operatorname{readout}\left(M, t + 1\right)\right) \le 2^{s} \land \operatorname{mag}\left(\operatorname{readout}\left(N, s + 1\right)\right) \le 2^{t}\right) \Rightarrow \operatorname{effective}\left(C, \operatorname{prod}\left(s, t, M, N\right)\right))}\right))}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/EffectiveIntervalMachines.effective_arithmetic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

const(r) emits the interval [r, r] at every step. level(M) is a number computed from the first interval of M. prod(s, t, M, N) starts M after t + 1 and N after s + 1 steps, and mag(J) is the greater absolute value of the two endpoints of J.

These are Omega.IntervalMachine.isEffective_const, isEffective_neg, isEffective_add, isEffective_mul_magnitudeLevel and isEffective_mul.

**Theorem 1.3 (Values of polynomials at effective machines).**

$${(\forall C, p, M, \operatorname{recursionClosed}\left(C\right) \Rightarrow \left(\left(\operatorname{effective}\left(C, M\right) \Rightarrow \operatorname{effective}\left(C, \operatorname{val}\left(p, M\right)\right)\right) \land {(\forall I, k, \operatorname{reads}\left(M, I\right) \Rightarrow \operatorname{readout}\left(\operatorname{val}\left(p, M\right), k\right) = \operatorname{horner}\left(p, \operatorname{I}\left(k + \operatorname{late}\left(p, M\right)\right)\right))}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/EffectiveIntervalMachines.effective_polynomial` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

p is a polynomial with rational coefficients, and horner(p, J) is its value at the interval J, computed in the nested form. late(p, M) is a number computed from p and the first interval of M. val(p, M) starts M after late(p, M) steps and emits the values of p at its intervals.

These are Omega.IntervalMachine.isEffective_polynomial and reads_polynomial.

**Theorem 1.4 (Inverses of effective machines away from zero).**

$${(\forall C, M, n, \left(\operatorname{recursionClosed}\left(C\right) \land \operatorname{effective}\left(C, M\right)\right) \Rightarrow \left(\left(\operatorname{avoidsZero}\left(\operatorname{readout}\left(M, n\right)\right) \Rightarrow {(\exists N, \operatorname{effective}\left(C, N\right) \land {(\forall s, u, \operatorname{overlap}\left(\operatorname{prod}\left(s, u, M, N\right), \operatorname{const}\left(1\right)\right))})}\right) \land {(\forall t, \operatorname{far}\left(n, t, M\right) \Rightarrow \left(\operatorname{effective}\left(C, \operatorname{inv}\left(n, t, M\right)\right) \land {(\forall s, u, \operatorname{overlap}\left(\operatorname{prod}\left(s, u, M, \operatorname{inv}\left(n, t, M\right)\right), \operatorname{const}\left(1\right)\right))}\right))}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/EffectiveIntervalMachines.effective_inverse` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

avoidsZero(J) says that both ends of J are positive, or both negative. far(n, t, M) says that at step n the lower end is at least 2^-t or the upper end at most -2^-t. inv(n, t, M) starts M after max(n, 2t) steps and emits inverted intervals.

These are Omega.IntervalMachine.exists_isEffective_inverse, isEffective_inv and overlap_mul_inv.

**Theorem 1.5 (A search replaces a given modulus).**

$${(\forall C, M, I, \left(\left(\left(\left(\left(\operatorname{searchClosed}\left(C\right) \land \operatorname{computableStep}\left(C, M\right)\right) \land \operatorname{reads}\left(M, I\right)\right) \land \operatorname{ordered}\left(I\right)\right) \land \operatorname{nested}\left(I\right)\right) \land {(\forall k, {(\exists n, \operatorname{width}\left(\operatorname{I}\left(n\right)\right) \le 2^{-k})})}\right) \Rightarrow {(\exists f, \left(\operatorname{in}\left(f, C\right) \land \operatorname{effective}\left(C, \operatorname{resample}\left(f, M\right)\right)\right) \land \operatorname{overlap}\left(\operatorname{resample}\left(f, M\right), M\right))})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/EffectiveIntervalMachines.effective_rate_by_search` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

computableStep(C, M) says that the states of M have a coding for which the step is computable in C. resample(f, M) emits at step k what M emits at step f(k). No rate of convergence is given for M. The statement needs a class closed under search, as the recursive functions are.

This is Omega.IntervalMachine.exists_isEffective_resample.

## References

- Truth anchor: `D5/S3/Analysis/IntervalStreams/EffectiveIntervalMachines.effective_arithmetic`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/EffectiveIntervalMachines.effective_inverse`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/EffectiveIntervalMachines.effective_polynomial`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/EffectiveIntervalMachines.effective_rate_by_search`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/EffectiveIntervalMachines.effective_streams_iff`
