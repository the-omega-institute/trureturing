# Central inflation and cyclic evaluations

## Abstract

A direct bar cochain obstruction for central extensions with elementary two-kernel.

**Theorem 1.1 (Telescoping without a normalization choice for the primitive).**

Lean statement: `D5/S3/HomologicalAlgebra/CentralInflationObstruction.bar_sum_coboundary`

*Proof.* Machine-checked in Lean as `D5/S3/HomologicalAlgebra/CentralInflationObstruction.bar_sum_coboundary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let J be any group, M any additive commutative group, and B a function on J squared with values in M. Write dB(a,b,c) = B(b,c) - B(ab,c) + B(a,bc) - B(a,b), and C(k,g) = B(g,k) - B(k,g). For every natural n, the sum of dB(x,x raised to j,x), for j less than n, equals C(x raised to n,x) + B(1,x) - B(x,1). This includes n = 0.

**Theorem 1.2 (A fourth power determines a binary character on the quotient).**

Lean statement: `D5/S3/HomologicalAlgebra/CentralInflationObstruction.central_character`

*Proof.* Machine-checked in Lean as `D5/S3/HomologicalAlgebra/CentralInflationObstruction.central_character` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let q from J to D be a surjective group homomorphism whose kernel is central and has exponent dividing two. Suppose f on D cubed is normalized in all three positions and dB(a,b,c) = f(q(a),q(b),q(c)). Whenever q(x raised to four) = 1, there exists a homomorphism chi from D to the multiplicative form of M, with square-one image, such that chi(q(g)) is the multiplicative form of C(x raised to four,g). The proof expands three bar differentials to establish additivity in the second argument, and the same shuffle establishes additivity in kernel arguments in the first position. The exponent-two condition gives twice C(k,g) = 0. For l in the kernel, antisymmetry gives C(x raised to four,l) = -C(l,x raised to four) = -4 C(l,x) = 0, which permits descent along q.

**Theorem 1.3 (The central inflation obstruction).**

Lean statement: `D5/S3/HomologicalAlgebra/CentralInflationObstruction.cyclic_evaluation_eq`

*Proof.* Machine-checked in Lean as `D5/S3/HomologicalAlgebra/CentralInflationObstruction.cyclic_evaluation_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under these hypotheses, let x and y have the same fourth power, lying in the kernel of q. Assume every homomorphism from D to the multiplicative form of M with square-one image takes equal values on q(x) and q(y). Then the sums of f(q(x),q(x) raised to j,q(x)) and f(q(y),q(y) raised to j,q(y)), for j less than four, agree. Normalization forces B(1,x) = B(x,1), so the telescoping formula identifies each sum with its alternating evaluation. The descended binary character then identifies those evaluations. Neither group is assumed abelian, f need not satisfy a cocycle identity, and M need not be divisible. In an application to a prescribed central extension, its kernel conditions, the common fourth power and the binary character comparison must all be verified separately. A sufficient alternative is that q(x) times the inverse of q(y) lies in the commutator subgroup of D: every character to an abelian group kills this subgroup, as expressed by Mathlib's Abelianization.commutator_subset_ker.

**Theorem 1.4 (Nonvanishing of the actual inflated cohomology class).**

Lean statement: `D5/S3/HomologicalAlgebra/CentralInflationObstruction.inflated_class_ne_zero`

*Proof.* Machine-checked in Lean as `D5/S3/HomologicalAlgebra/CentralInflationObstruction.inflated_class_ne_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let z be a degree-three cocycle of Mathlib's trivial integer representation of D on M, and let f(a,b,c) be its inhomogeneous cochain evaluated at the three-entry vector (a,b,c). Assume f is normalized, and retain the central kernel, exponent-two and lift conditions above. If the two length-four cyclic evaluations differ, then the pullback of the cohomology class of z along q is nonzero in Mathlib's third group cohomology of J. A zero class would supply a two-cochain primitive through the homology projection's kernel criterion. Mathlib's degree-two cochain isomorphism identifies its differential with the explicit bar formula, contradicting the cochain obstruction. This conclusion concerns inflation itself, rather than only nonvanishing of the original class on D.

## References

- Truth anchor: `D5/S3/HomologicalAlgebra/CentralInflationObstruction.bar_sum_coboundary`
- Truth anchor: `D5/S3/HomologicalAlgebra/CentralInflationObstruction.central_character`
- Truth anchor: `D5/S3/HomologicalAlgebra/CentralInflationObstruction.cyclic_evaluation_eq`
- Truth anchor: `D5/S3/HomologicalAlgebra/CentralInflationObstruction.inflated_class_ne_zero`
