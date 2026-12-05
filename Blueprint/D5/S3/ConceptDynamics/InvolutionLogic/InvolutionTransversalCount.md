# Involution Transversal Count

## Abstract

An involution has no orbit transversal if it fixes a point; otherwise it has 2^(n/2) on n points and 2^|X| on an infinite type.

**Theorem 1.1 (Orbit transversals of an involution on a finite type).**

$$\forall X: \operatorname {Type}, [\operatorname {Finite}(X)], J: X \to X, \operatorname {Involutive}(J) \Rightarrow \operatorname {Nat.card}(\{S: \operatorname {Set}(X) // \operatorname {OrbitTransversal}(J, S)\}) = \text{if} (\exists x: X, J(x) = x) \text{then} 0 \text{else} 2^{\operatorname {Nat.card}(X) / 2}.$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/InvolutionLogic/InvolutionTransversalCount.nat_card_orbitTransversal_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

An orbit transversal of J is a set S such that J(x) lies in S exactly when x does not. A fixed point x would have to lie in S and outside S at once, so an involution with a fixed point has no transversal and the count is 0.

Without fixed points every orbit of the involution has exactly two points. A well-order of X selects the smaller end of every orbit; these ends form a reference transversal R. A transversal S is determined by the set of points of R that it keeps, because off R the point J(x) lies in R and x lies in S exactly when J(x) does not. Every subset of R arises in this way, so transversals correspond bijectively to subsets of R.

The involution maps R bijectively onto its complement, so X has exactly twice as many points as R. Hence the number of points n is even, R has n/2 points, and there are 2^(n/2) transversals. For the eight vertices of the three-cube with the antipodal map this gives 2^4 = 16 transversals; on two points with the swap it gives 2.

Involutivity cannot be dropped. On the integers modulo 4 the map x to x + 1 has no fixed point, but a transversal is determined by whether it contains 0, so there are at most two transversals rather than 2^2 = 4. Finiteness cannot be dropped from this form: on the natural numbers times the Booleans, with the involution that flips the Boolean coordinate, the transversals form an infinite set, whose natural-number cardinality is 0, while the right-hand side is 2^0 = 1. Infinite carriers are covered by the cardinal form below.

No decidability instance is assumed; the condition of the conditional is decided classically.

**Theorem 1.2 (Orbit transversals of an involution on an infinite type).**

$$\forall X: \operatorname {Type}, [\operatorname {Infinite}(X)], J: X \to X, \operatorname {Involutive}(J) \Rightarrow \operatorname {Cardinal.mk}(\{S: \operatorname {Set}(X) // \operatorname {OrbitTransversal}(J, S)\}) = \text{if} (\exists x: X, J(x) = x) \text{then} 0 \text{else} 2^{\operatorname {Cardinal.mk}(X)}.$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/InvolutionLogic/InvolutionTransversalCount.mk_orbitTransversal_eq_of_infinite` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The fixed-point case is the same as for finite types. Without fixed points there are again 2^|R| transversals, one for each subset of the reference transversal R, and X splits into R and its image under the involution, so |X| = |R| + |R|.

For infinite X the set R is infinite, so |R| + |R| = |R| = |X| and the transversals are exactly as many as the subsets of X.

Neither hypothesis can be dropped. On the natural numbers times the integers modulo 3, the map (n, k) to (n, k + 1) has no fixed point, but it is not an involution and has no transversal: along the cycle (0, 0), (0, 1), (0, 2) membership would have to alternate around a cycle of odd length. The count is 0, while 2^|X| is nonzero. On the two Booleans the swap is a fixed-point-free involution of a finite type with 2 transversals, while 2^|X| = 4.

Together with the finite form, this determines the number of orbit transversals of every involution of every type.

## References

- Truth anchor: `D5/S3/ConceptDynamics/InvolutionLogic/InvolutionTransversalCount.mk_orbitTransversal_eq_of_infinite`
- Truth anchor: `D5/S3/ConceptDynamics/InvolutionLogic/InvolutionTransversalCount.nat_card_orbitTransversal_eq`
- Dependency: [D5/S3/ConceptDynamics/InvolutionLogic/InvolutionTransversal](InvolutionTransversal.md)
