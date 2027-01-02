# Numbers given by effective machines

## Abstract

Zeros of rational polynomials and quadratic irrational numbers have effective interval machines, no computable list contains all effective numbers, and recursive machines give more numbers than primitive recursive ones.

A machine emits at every step an interval with rational endpoints and hands over the next state or stops. dyadic(I) says that the intervals I(k) are ordered, nested and at most 2^-k wide. overlap(M, N) says that at every step both machines have stopped or emit overlapping intervals. reads(M, I) says that M never stops and emits I(k) at step k.

The class C is a property of functions on the natural numbers. recursionClosed(C) says that it contains zero, the successor and the two components of a pair and is closed under pairing, composition and recursion, and searchClosed(C) adds least zeros. effective(C, M) says that dyadic holds for the readout of M and that the states have a coding for which the step is computable in C.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (One program for the zeros of all rational polynomials).**

$${(\forall C, \operatorname{recursionClosed}\left(C\right) \Rightarrow \left(\operatorname{computable}\left(C, zeros\right) \land {(\forall p, I, \operatorname{ordered}\left(I\right) \Rightarrow \left(\operatorname{effective}\left(C, \operatorname{root}\left(p, I\right)\right) \land \left(\operatorname{change}\left(p, I\right) \Rightarrow \left(\left({(\forall k, J, \operatorname{readout}\left(\operatorname{root}\left(p, I\right), k\right) = J \Rightarrow \left(\operatorname{inside}\left(J, I\right) \land \operatorname{change}\left(p, J\right)\right))} \land \operatorname{effective}\left(C, \operatorname{val}\left(p, \operatorname{root}\left(p, I\right)\right)\right)\right) \land \operatorname{overlap}\left(\operatorname{val}\left(p, \operatorname{root}\left(p, I\right)\right), \operatorname{const}\left(0\right)\right)\right)\right)\right))}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/EffectiveNumbers.zeros_by_one_program` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

root(p, I) is the bisection of I for the sign of p, and the function zeros takes the coefficients of p, the interval I and a number k to the interval that root(p, I) emits at step k. change(p, I) says that p has a value at most zero at one end of I and a value at least zero at the other, and inside(J, I) that J lies in I. val(p, M) evaluates p at the machine M in the nested form, and const(0) is the machine that always emits [0, 0].

These are Omega.IntervalMachine.computable_root, isEffective_root, root_enclosure, isEffective_polynomial and polynomial_root.

**Theorem 1.2 (When the quadratic machines are effective).**

$${(\forall C, \operatorname{recursionClosed}\left(C\right) \Rightarrow \left(\left({(\forall D, a, b, x, \operatorname{computableStep}\left(C, \operatorname{quadraticFrom}\left(D, a, b, x\right)\right))} \land {(\forall D, a, b, c, \left(\left(\left(a \cdot a + c = D \cdot b \cdot b \land 0 < a\right) \land 0 < c\right) \land 2 \le D\right) \Rightarrow \left(\operatorname{effective}\left(C, \operatorname{quadratic}\left(D, a, b\right)\right) \Leftrightarrow c \le 2 \cdot a \cdot b\right))}\right) \land {(\forall p, q, 0 < q \Rightarrow \left(\operatorname{effective}\left(C, \operatorname{pell}\left(p, q\right)\right) \Leftrightarrow \left(p \cdot p \le 2 \cdot q \cdot q + q \cdot \left(p + q\right) \land 2 \cdot q \cdot q \le p \cdot p + q \cdot \left(p + q\right)\right)\right))}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/EffectiveNumbers.pell_machines_effective_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each machine emits the interval between its state p/q and the next fraction. quadraticFrom(D, a, b, x) starts with the fraction x and multiplies p + q r by a + b r, where r is a square root of D, and quadratic(D, a, b) is this machine for x = a/b. computableStep(C, M) says that the states of M have a coding for which the step is computable in C, so the conditions concern only the nesting and the width 2^-k. pell(p, q) has the start p/q and the next fraction (p + 2q)/(p + q).

These are Omega.IntervalMachine.effective_quadratic, isEffective_quadratic_iff and isEffective_pell_iff.

**Theorem 1.3 (No computable list contains all effective numbers).**

$${(\forall C, F, \left(\operatorname{recursionClosed}\left(C\right) \land \operatorname{computable}\left(C, F\right)\right) \Rightarrow {(\exists N, \operatorname{effective}\left(C, N\right) \land {(\forall n, M, \left(\operatorname{dyadic}\left(M\right) \land \operatorname{reads}\left(M, \operatorname{F}\left(n\right)\right)\right) \Rightarrow \left(\neg \operatorname{overlap}\left(N, M\right)\right))})})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/EffectiveNumbers.number_outside_effective_list` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

F is a family of sequences of intervals, and computable(C, F) says that the interval F(n, k) is computable from n and k together. The machine M has states of any type and need not be effective.

This is Omega.IntervalMachine.exists_isEffective_overlaps_none.

**Theorem 1.4 (Recursive machines reach more numbers).**

$${(\forall M, \operatorname{effective}\left(primitive, M\right) \Rightarrow \operatorname{effective}\left(recursive, M\right))} \land {(\exists N, \operatorname{effective}\left(recursive, N\right) \land {(\forall M, \operatorname{effective}\left(primitive, M\right) \Rightarrow \left(\neg \operatorname{overlap}\left(N, M\right)\right))})}$$

*Proof.* Machine-checked in Lean as `D5/S3/Analysis/IntervalStreams/EffectiveNumbers.recursive_number_without_primitive_recursive_machine` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

recursive and primitive are the classes of recursive and of primitive recursive functions.

These are Omega.IntervalMachine.IsEffective.mono, applied to Omega.Computability.recursive_of_primitiveRecursive, and Omega.IntervalMachine.exists_recursive_overlaps_no_primitiveRecursive.

## References

- Truth anchor: `D5/S3/Analysis/IntervalStreams/EffectiveNumbers.number_outside_effective_list`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/EffectiveNumbers.pell_machines_effective_iff`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/EffectiveNumbers.recursive_number_without_primitive_recursive_machine`
- Truth anchor: `D5/S3/Analysis/IntervalStreams/EffectiveNumbers.zeros_by_one_program`
