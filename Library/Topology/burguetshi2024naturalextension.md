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

Liang–Shi prove the algebraic cases, and Pessil proves metric
mean dimension equality for specified metrics. The cover argument
uses arbitrary continuous self-maps and the topological invariant.

[Burguet–Shi, Question 3.6](https://arxiv.org/html/2105.09708v1#S3.Thmthm6)
· [Liang–Shi, Questions 1.1 and 1.3](https://arxiv.org/html/2203.01122v3#S1.Thmtheorem1)
· [Pessil, Theorem B](https://arxiv.org/html/2407.07682v2#Thmmaintheorem2)
· [Complete proof and deferred Lean scope](https://github.com/the-omega-institute/trureturing-requests/issues/1221)
