# Arithmetic on machines that emit intervals

## Abstract

Machines that emit nested rational intervals of width at most 2^-k at step k are closed under sums, products and inverses away from zero, and these respect overlap at every step.

A machine M emits at every step an interval with rational endpoints and hands over the next state or stops. dyadic(M) says that the machine never stops and that its intervals are ordered, nested and at most 2^-k wide at step k. overlap(M, N) says that at every step both machines have stopped or emit overlapping intervals.

sum(M, N) starts both machines one step later. prod(s, t, M, N) starts M after t + 1 and N after s + 1 steps. inv(n, t, M) starts M after max(n, 2t) steps and emits inverted intervals. item(M, k) is the interval emitted at step k, and mag(I) is the greater absolute value of the two endpoints of I.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (The class depends on the reached states only).**

$${(\forall I, \operatorname{dyadic}\left(\operatorname{machine}\left(I\right)\right) \Leftrightarrow \operatorname{dyadicSequence}\left(I\right))} \land {(\forall M, \operatorname{dyadic}\left(M\right) \Leftrightarrow {(\forall k, s, \operatorname{state}\left(M, k\right) = s \Rightarrow \left(\left(\operatorname{ordered}\left(\operatorname{out}\left(M, s\right)\right) \land \operatorname{width}\left(\operatorname{out}\left(M, s\right)\right) \le \frac{1}{2^{k}}\right) \land {(\exists t, \operatorname{next}\left(M, s\right) = t \land \operatorname{inside}\left(\operatorname{out}\left(M, t\right), \operatorname{out}\left(M, s\right)\right))}\right))})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/PointedIntervalMachines.class_depends_on_reached_states` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

dyadicSequence(I) is the condition on a sequence, and state(M, k) is the state after k steps.

These are Omega.IntervalMachine.isDyadic_ofStream_iff and isDyadic_iff_orbit.

**Theorem 1.2 (Overlap is an equivalence on the class).**

$${(\forall M, N, K, \left(\left(\operatorname{dyadic}\left(M\right) \land \operatorname{dyadic}\left(N\right)\right) \land \operatorname{dyadic}\left(K\right)\right) \Rightarrow \left(\left(\operatorname{overlap}\left(M, M\right) \land \left(\operatorname{overlap}\left(M, N\right) \Rightarrow \operatorname{overlap}\left(N, M\right)\right)\right) \land \left(\left(\operatorname{overlap}\left(M, N\right) \land \operatorname{overlap}\left(N, K\right)\right) \Rightarrow \operatorname{overlap}\left(M, K\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/PointedIntervalMachines.overlap_is_equivalence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Transitivity uses that the widths of N tend to zero. It fails for wide intervals.

These are Omega.IntervalMachine.overlap_refl, overlap_symm and overlap_trans.

**Theorem 1.3 (The sum of two machines).**

$${(\forall M, N, X, Y, \left(\left(\operatorname{dyadic}\left(M\right) \land \operatorname{dyadic}\left(N\right)\right) \Rightarrow \operatorname{dyadic}\left(\operatorname{sum}\left(M, N\right)\right)\right) \land \left(\left(\operatorname{overlap}\left(M, X\right) \land \operatorname{overlap}\left(N, Y\right)\right) \Rightarrow \operatorname{overlap}\left(\operatorname{sum}\left(M, N\right), \operatorname{sum}\left(X, Y\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/PointedIntervalMachines.sum_machine` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

One extra step for both machines is enough.

These are Omega.IntervalMachine.isDyadic_add and overlap_add.

**Theorem 1.4 (The product of two machines).**

$${(\forall M, N, X, Y, \left({(\forall s, t, \left(\left(\left(\operatorname{dyadic}\left(M\right) \land \operatorname{dyadic}\left(N\right)\right) \land \operatorname{mag}\left(\operatorname{item}\left(M, t + 1\right)\right) \le 2^{s}\right) \land \operatorname{mag}\left(\operatorname{item}\left(N, s + 1\right)\right) \le 2^{t}\right) \Rightarrow \operatorname{dyadic}\left(\operatorname{prod}\left(s, t, M, N\right)\right))} \land \left(\left(\operatorname{dyadic}\left(M\right) \land \operatorname{dyadic}\left(N\right)\right) \Rightarrow \operatorname{dyadic}\left(\operatorname{prod}\left(\operatorname{level}\left(M\right), \operatorname{level}\left(N\right), M, N\right)\right)\right)\right) \land {(\forall s, t, a, b, \left(\left(\left(\left(\left(\operatorname{nested}\left(M\right) \land \operatorname{nested}\left(X\right)\right) \land \operatorname{nested}\left(N\right)\right) \land \operatorname{nested}\left(Y\right)\right) \land \operatorname{overlap}\left(M, X\right)\right) \land \operatorname{overlap}\left(N, Y\right)\right) \Rightarrow \operatorname{overlap}\left(\operatorname{prod}\left(s, t, M, N\right), \operatorname{prod}\left(a, b, X, Y\right)\right))})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/PointedIntervalMachines.product_machine` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

level(M) is a number computed from the first interval of M. nested(M) says that M never stops and that each of its intervals contains all later ones. The two ends need not be in order.

These are Omega.IntervalMachine.isDyadic_mul, isDyadic_mul_magnitudeLevel and overlap_mul.

**Theorem 1.5 (The inverse of a machine away from zero).**

$${(\forall M, N, \left(\operatorname{dyadic}\left(M\right) \land \operatorname{dyadic}\left(N\right)\right) \Rightarrow \left(\left({(\forall n, t, \operatorname{far}\left(n, t, M\right) \Rightarrow \left(\left(\operatorname{dyadic}\left(\operatorname{inv}\left(n, t, M\right)\right) \land \operatorname{avoidsZero}\left(\operatorname{inv}\left(n, t, M\right)\right)\right) \land {(\forall a, b, \operatorname{overlap}\left(\operatorname{prod}\left(a, b, M, \operatorname{inv}\left(n, t, M\right)\right), one\right))}\right))} \land {(\forall n, \operatorname{avoidsZeroAt}\left(M, n\right) \Rightarrow \operatorname{far}\left(n, \operatorname{gap}\left(n, M\right), M\right))}\right) \land {(\forall n, t, a, b, \left(\left(\operatorname{far}\left(n, t, M\right) \land \operatorname{far}\left(a, b, N\right)\right) \land \operatorname{overlap}\left(M, N\right)\right) \Rightarrow \operatorname{overlap}\left(\operatorname{inv}\left(n, t, M\right), \operatorname{inv}\left(a, b, N\right)\right))}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/PointedIntervalMachines.inverse_machine` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

avoidsZeroAt(M, n) says that both ends of the interval at step n are positive, or both negative. avoidsZero(M) says this for every step. gap(n, M) is computed from its denominators. far(n, t, M) says that the lower end is at least 2^-t or the upper end at most -2^-t, and one is the machine with the constant interval [1, 1].

These are Omega.IntervalMachine.isDyadic_inv, isDyadic_inv_gapLevel, overlap_inv and overlap_mul_inv.

**Theorem 1.6 (Reading a machine at later steps).**

$${(\forall M, I, m, \left(\left(\left(\operatorname{reads}\left(M, I\right) \land \operatorname{ordered}\left(I\right)\right) \land \operatorname{nested}\left(I\right)\right) \land \operatorname{modulus}\left(m, I\right)\right) \Rightarrow \operatorname{dyadic}\left(\operatorname{resample}\left(\operatorname{level}\left(m\right), M\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/PointedIntervalMachines.reindexed_machine` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

modulus(m, I) says that for every rational e > 0 the width of I(k) is at most e from level m(e) on, and level(m) sends k to the greatest of the numbers j and m(2^-j) with j at most k.

This is Omega.IntervalMachine.isDyadic_resample.

**Theorem 1.7 (Finite machines and finite-state sequences).**

$${(\forall I, n, \operatorname{generated}\left(I, n\right) \Leftrightarrow {(\exists S, l, M, J, \left(\left(\operatorname{length}\left(l\right) \le n \land {(\forall s, \operatorname{member}\left(s, l\right))}\right) \land \operatorname{reads}\left(M, J\right)\right) \land \operatorname{same}\left(I, J\right))})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/PointedIntervalMachines.finite_state_sequences_are_machine_readouts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

generated(I, n) says that there are at most n states, a map from states to states, a start and an interval for each state, and that the intervals along the orbit of the start equal those of I, where equality compares the two ends as rational numbers.

This is Omega.IntervalMachine.generatedBy_iff_machine.

**Theorem 1.8 (Which starts give a machine of the class).**

$${(\forall D, a, b, c, \left(\left(\left(a \cdot a + c = D \cdot b \cdot b \land 0 < a\right) \land 0 < c\right) \land 2 \le D\right) \Rightarrow \left(\operatorname{dyadic}\left(\operatorname{quadratic}\left(D, a, b\right)\right) \Leftrightarrow c \le 2 \cdot a \cdot b\right))} \land {(\forall p, q, 0 < q \Rightarrow \left(\operatorname{dyadic}\left(\operatorname{pell}\left(p, q\right)\right) \Leftrightarrow \left(p \cdot p \le 2 \cdot q \cdot q + q \cdot \left(p + q\right) \land 2 \cdot q \cdot q \le p \cdot p + q \cdot \left(p + q\right)\right)\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/PointedIntervalMachines.quadratic_machine_starts` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each machine emits the interval between its state p/q and the next fraction, which it hands over. quadratic(D, a, b) starts with a/b, and its next fraction comes from the product of p + q r and a + b r, where r is a square root of D. pell(p, q) has the start p/q and the next fraction (p + 2q)/(p + q).

These are Omega.IntervalMachine.isDyadic_quadratic_iff and isDyadic_pell_iff.

## References

- Truth anchor: `D5/S3/Analysis/IntervalStreams/PointedIntervalMachines.class_depends_on_reached_states`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/PointedIntervalMachines.finite_state_sequences_are_machine_readouts`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/PointedIntervalMachines.inverse_machine`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/PointedIntervalMachines.overlap_is_equivalence`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/PointedIntervalMachines.product_machine`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/PointedIntervalMachines.quadratic_machine_starts`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/PointedIntervalMachines.reindexed_machine`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/PointedIntervalMachines.sum_machine`
