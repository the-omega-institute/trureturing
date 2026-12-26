# Rational values of the triangle excess

## Abstract

The rational numbers that occur as the squared half-excess tangent of a rational spherical triangle, in every dimension from two on.

**Theorem 1.1 (The two-sphere).**

$$\operatorname{excessValues}\left(3\right) = \{t\in \mathbb{Q} \mid \exists r \in \mathbb{Q},\; t = r^{2}\}$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/RationalTriangleExcess.excessValues_three` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For unit vectors a, b, c put D = 1 + a·b + b·c + c·a, and let Δ be the determinant of their Gram matrix. By the classical half-excess formula, which is not formalized in this module, Δ/D^2 is the square of the tangent of E/2, where E is the angle excess of the spherical triangle with these vertices. The set excessValues(n) consists of the numbers Δ/D^2 over all triples of unit vectors with n rational coordinates and D not zero. The index n counts coordinates, so the sphere has dimension n - 1. Degenerate triples are included. They have Δ = 0 and are the only ones with value 0.

With three coordinates Δ is the square of the determinant of the matrix with rows a, b, c, so Δ/D^2 is the square of a rational number. The converse uses stereographic coordinates. A rational vector p with n - 1 coordinates gives the rational unit vector s(p) with first coordinate (1 - |p|^2)/(1 + |p|^2) and remaining coordinates 2p/(1 + |p|^2). If p and q are orthogonal and e is the first basis vector, then the triple e, s(p), s(q) has D = 4/((1 + |p|^2)(1 + |q|^2)) and Δ = 16|p|^2|q|^2/((1 + |p|^2)^2(1 + |q|^2)^2), so its value is |p|^2|q|^2. The choice p = (1, 0), q = (0, r) gives r^2.

**Theorem 1.2 (The three-sphere and the four-sphere).**

$$\forall n\in \mathbb{N}, (4 \le n \land n \le 5) \Rightarrow \operatorname{excessValues}\left(n\right) = \{t\in \mathbb{Q} \mid \exists r \in \mathbb{Q},\; \exists s \in \mathbb{Q},\; \exists u \in \mathbb{Q},\; t = r^{2}+s^{2}+u^{2}\}$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/RationalTriangleExcess.excessValues_of_four_le_of_le_five` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The dimension bounds say that n is 4 or 5. Appending a zero coordinate to all three vectors keeps D and Δ, so excessValues(n) grows with n. It therefore suffices to show that every value for n = 5 is a sum of three rational squares and that every such sum is a value for n = 4.

For n = 5 the Gram criterion for rational unit triples in five coordinates says that Δ is a sum of three rational squares. Dividing by the rational square D^2 keeps this property.

For n = 4 it is enough, by the stereographic computation, to write r^2 + s^2 + u^2 as |p|^2|q|^2 with orthogonal rational vectors p and q in three-space. If P = r^2 + s^2 is not zero, take p = (-s, r, 0) and q = (-ur/P, -us/P, 1). Then |p|^2 = P and |q|^2 = u^2/P + 1. If P = 0, take p = (1, 0, 0) and q = (0, u, 0).

Two remarks are not theorems of this module. First, the two spheres have the same values but do not realize the same triples of inner products. The triple (a·b, a·c, b·c) = (3/4, 3/4, 1) occurs for n = 5 but not for n = 4, because 1 - 9/16 = 7/16 is a sum of four rational squares but not of three. Second, the value 7 does not occur here, because 7 is not a sum of three rational squares.

**Theorem 1.3 (Spheres of dimension at least five).**

$$\forall n\in \mathbb{N}, (6 \le n) \Rightarrow \operatorname{excessValues}\left(n\right) = \{t\in \mathbb{Q} \mid 0 \le t\}$$

*Proof.* Machine-checked in Lean as `D5/S3/QuadraticForms/RationalTriangleExcess.excessValues_of_six_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The Cauchy-Schwarz inequality for the components of b and c orthogonal to a gives Δ at least 0, so every value is nonnegative.

Conversely let t be a nonnegative rational number and put x = (1 - t)/(1 + t). Then 1 - x^2 = 4t/(1 + t)^2 is a nonnegative rational number, hence a sum of four rational squares, the squared length of a rational vector w with four coordinates. The first two basis vectors of six-dimensional space together with (x, 0, w) are unit vectors with D = 1 + x = 2/(1 + t) and Δ = 1 - x^2, so the value is t. Zero coordinates extend the triple to larger n.

One remark is not a theorem of this module. The bound 6 is sharp, since the value 7 occurs for n = 6 and not for n = 5. The second part uses that 7 is not a sum of three rational squares, which follows from the three-square criterion D5/S3/QuadraticForms/LegendreThreeSquares.rational_ternary_iff.

## References

- Truth anchor: `D5/S3/QuadraticForms/RationalTriangleExcess.excessValues_of_four_le_of_le_five`
- Truth anchor: `D5/S3/QuadraticForms/RationalTriangleExcess.excessValues_of_six_le`
- Truth anchor: `D5/S3/QuadraticForms/RationalTriangleExcess.excessValues_three`
- Dependency: [D5/S3/Quantum/AURICOmega/RationalUnitTripleGram](../Quantum/AURICOmega/RationalUnitTripleGram.md)
- Dependency: [D5/S3/Quantum/Entanglement/Marginals/RationalQubitMixedEndpoint](../Quantum/Entanglement/Marginals/RationalQubitMixedEndpoint.md)
