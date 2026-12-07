---
bibkey: burguetshi2024naturalextension
authors: David Burguet and Ruxi Shi
year: 2024
title: Mean dimension of continuous cellular automata
doi: 10.1007/s11856-023-2493-9
url: https://arxiv.org/abs/2105.09708v1
claim: Question 3.6 asks whether a general continuous cellular automaton and its natural extension have equal topological mean dimension.
strata_touched: []
license: citation-only
triage: anchor
---

# Natural extensions preserve topological mean dimension

For every continuous self-map \(T:X\to X\) of a nonempty compact
Hausdorff space, the natural extension \((Y,S)\) has the same
topological mean dimension. For every finite open cover of
\(X\), its local mean dimension equals that of its pullback
along the current-coordinate projection \(p_0:Y\to X\).
This answers Burguet–Shi Question 3.6 and Liang–Shi Questions
1.1 and 1.3 in their compact metrizable settings.

The proof uses the fixed-cover formula
\[
D_Y(p_0^{-1}\mathcal A)
=\min_{m\ge 0}D_X((T^m)^{-1}\mathcal A).
\]
Extend an order-minimizing refinement from the inverse limit to
an open neighborhood with the same order. The compact partial
history spaces eventually lie in that neighborhood. A truncated
history of length \(m\) pulls the refinement back to \(X\) with
present coordinate \(T^m x\).

Choose the delay \(m\) after fixing a time-block length. The
initial \(m\) iterates contribute zero to the time average, and
subadditivity bounds the rest by the copied block order. Finite
cylinder refinements on the natural extension give the global
equality. The argument also proves equality with the restriction
to the stable image and allows infinite mean dimension.

Liang–Shi prove the algebraic cases and give stable-image equality
for compact metrizable systems in Lemma 4.1. Pessil proves metric
mean dimension equality for specified metrics. The cover argument
uses arbitrary continuous self-maps and the topological invariant.

[Burguet–Shi, Question 3.6](https://arxiv.org/html/2105.09708v1#S3.Thmthm6)
· [Liang–Shi, Questions 1.1 and 1.3](https://arxiv.org/html/2203.01122v3#S1.Thmtheorem1)
· [Liang–Shi, Lemma 4.1](https://arxiv.org/html/2203.01122v3#S4.Thmtheorem1)
· [Pessil, Theorem B](https://arxiv.org/html/2407.07682v2#Thmmaintheorem2)
· [Complete proof and deferred Lean scope](https://github.com/the-omega-institute/trureturing-requests/issues/1221)

## Conditional mean dimension

Let a compact Hausdorff self-map system factor onto another
nonempty compact Hausdorff self-map system. The induced map of
natural extensions preserves conditional mean dimension. This
holds also for the local invariant of each finite open cover and
its present-coordinate pullback. The conditional order is Liang's
global cover order subject to refinement on each individual
factor fibre, computed along forward time intervals.

A closed shrinking of the conditional refinement extends to a
neighborhood of the natural-extension space. For each shrunk
member, projecting its closed forbidden pieces to the base
product gives finitely many neighborhoods on which the refining
member can be chosen. Truncated histories over the same point
of the original base then have equal padded base histories.
The pullback is therefore a conditional refinement of the same
order, and the fixed-block averaging argument applies.

[Liang, conditional cover order](https://arxiv.org/html/2001.02603#S2.SS2)
· [Proof and deferred Lean scope](https://github.com/the-omega-institute/trureturing-requests/issues/1221#issuecomment-7338256154)
