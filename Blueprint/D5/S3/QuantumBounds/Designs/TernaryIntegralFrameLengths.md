# Lengths of three-dimensional equal-norm tight integer frames

## Abstract

Which numbers of equal-length integer columns can form a tight frame in three dimensions?

**Theorem 1.1 (The four exceptional lengths).**

$$\forall m \in \mathbb{N},\; 3 \le m \Rightarrow \left(\left(\exists n \in \mathbb{N},\; \exists U \in \operatorname {Matrix}\left(\operatorname {Fin}\left(3\right), \operatorname {Fin}\left(m\right), \mathbb{Z}\right),\; 0 < n \land \left(\left(\forall j \in \operatorname {Fin}\left(m\right),\; \sum_{i \in \operatorname {Fin}\left(3\right)} \operatorname {U}\left(i, j\right)^{2} = n\right) \land 3 U U^{T} = m n I_{3}\right)\right) \Leftrightarrow \left(\neg m \in \{5,7,10,13\}\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/QuantumBounds/Designs/TernaryIntegralFrameLengths.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every integer m at least three, consider integer matrices U with three rows and m columns. The columns have the same positive squared norm n, and three times the product of U with its transpose equals mn times the three-dimensional identity matrix. Repeated columns are allowed.

Reduce a single column modulo eight. When its squared norm is one modulo four, count the unique odd coordinate in each row. When the norm is two modulo four, count the unique even coordinate. In both cases, summing the column congruences and using row orthogonality gives incompatible counts at the four exceptional lengths. For a norm of three modulo four the sum of the three off-diagonal products gives another contradiction. The remaining norms force all entries to be even. Division by two preserves the frame equations and divides the positive squared norm by four, yielding descent.

A scaled coordinate basis, the tetrahedron, and length-eleven and length-sixteen frames give the initial lengths. The latter two have squared column norm nine, so a coordinate basis scaled by three can be adjoined arbitrarily often. Two copies of the tetrahedron give length eight.

## References

- Truth anchor: `D5/S3/QuantumBounds/Designs/TernaryIntegralFrameLengths.result`
