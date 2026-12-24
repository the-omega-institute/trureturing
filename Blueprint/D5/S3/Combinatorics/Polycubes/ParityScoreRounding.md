# Parity Rounding for Signed Scores

## Abstract

A common rounding of an attained box optimum preserves all signed affine scores within a dimension-dependent loss.

**Theorem 1.1 (Simultaneous rounding of an attained optimum).**

$$\begin{aligned}\operatorname{BoxData}\left(I, J, l, u, a, c\right) \Rightarrow\\\exists x, t, \operatorname{Feasible}\left(x, t\right)\\\land (\forall y, s, \operatorname{Feasible}\left(y, s\right) \Rightarrow s \le t)\\\land (\exists z, \operatorname{Parity}\left(z\right) \land (\forall j, t-E \le \operatorname{Score}\left(j, z\right)))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/ParityScoreRounding.signed_parity_approximation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let I be a finite coordinate set and J a finite nonempty set of rows. The integer endpoints l(i) and u(i) satisfy l(i) at most u(i) and differ by an even integer. Row j has a real offset c(j) and coefficients a(j,i) in the set consisting of minus one and one. Feasible(x,t) means that x lies in the real box and that t is at most every row score. Parity(z) means that every z(i) is an integer in its interval and congruent to l(i) modulo two.

The loss E is the minimum of the coordinate count and the row count minus one, except that the latter term is replaced by one when there are exactly three rows. There is a feasible optimizer (x,t) and one parity vector z such that every row at z has score at least t minus E.

Choose an extreme optimizer by restricting the hypograph to a compact upper slice. Perturbations supported in the strictly interior coordinates and the objective must inject into the row variations. A nonzero kernel direction would allow small perturbations of opposite signs in the same feasible set. The interior-coordinate count is therefore at most the row count minus one. Nearest parity rounding fixes every endpoint and costs at most one per interior coordinate. With three rows and two interior coordinates, the three projected signs miss at least one of the four sign pairs. If nearest rounding costs more than one, choose the neighboring corner that assigns the largest loss to the missing pair.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/ParityScoreRounding.signed_parity_approximation`
