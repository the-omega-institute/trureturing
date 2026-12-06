# Signed sums on marked binary spaces

## Abstract

Exact integer background elimination for marked binary flows.

Let V be a finite binary vector space and B a symmetric bilinear form. The integer character sends zero to one and one to minus one. The phase of two flows x and y is B(x,x)+B(y,y)+B(x,y), computed in the binary field.

**Theorem 1.1 (The unmarked sum).**

$$\operatorname{Eq}\left(\operatorname{background}\left(B\right), \operatorname{Pow}\left(\operatorname{Neg}\left(2\right), \operatorname{Add}\left(\operatorname{BinaryDimension}\left(V\right), \operatorname{BinaryDimension}\left(\operatorname{Radical}\left(B\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/MarkedBinaryFlows/Elimination.background_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every symmetric pairing the sum of the integer character over both flow variables is minus two raised to the sum of the dimension of V and the dimension of the radical of B. Character orthogonality gives the absolute value. Rotation of a pair to (y,x+y) partitions the negative terms into triples and determines the sign modulo three.

Now fix a background subspace K. A coefficient is the integer sum over two affine cosets. Call a coset surviving if it meets the orthogonal complement of K. For surviving cosets choose a representative in that complement.

**Theorem 1.2 (Coefficient of a pair of cosets).**

$$\operatorname{Eq}\left(\operatorname{fiber}\left(B, K, x, y\right), \operatorname{IfThenElse}\left(\operatorname{BothCosetsSurvive}\left(K, x, y\right), \operatorname{Mul}\left(\operatorname{OrthogonalLiftSign}\left(x, y\right), \operatorname{Pow}\left(\operatorname{Neg}\left(2\right), \operatorname{Add}\left(\operatorname{BinaryDimension}\left(K\right), \operatorname{BinaryDimension}\left(\operatorname{Radical}\left(\operatorname{Restrict}\left(B, K\right)\right)\right)\right)\right)\right), 0\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/MarkedBinaryFlows/Elimination.marked_fiber_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If either coset has no orthogonal representative, its coefficient is zero. Otherwise it is the sign of the phase of the two chosen orthogonal lifts times the unmarked factor for B restricted to K. Translating by a radical vector pairs opposite signs in each vanishing coefficient.

**Theorem 1.3 (Elimination for arbitrary weights).**

$$\operatorname{Eq}\left(\operatorname{WeightedTwoReplicaSum}\left(B, pi, weight\right), \operatorname{Mul}\left(\operatorname{Pow}\left(\operatorname{Neg}\left(2\right), \operatorname{Add}\left(\operatorname{BinaryDimension}\left(K\right), \operatorname{BinaryDimension}\left(\operatorname{Radical}\left(\operatorname{Restrict}\left(B, K\right)\right)\right)\right)\right), \operatorname{WeightedOrthogonalLiftSum}\left(B, pi, weight\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/MarkedBinaryFlows/Elimination.weighted_marked_elimination` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a linear marking pi from V into any finite binary space, take K to be its kernel. Let the weight of a pair depend arbitrarily on its two labels and take values in any commutative ring. The sum over V squared equals the unmarked factor for K times the weighted sum of the lift signs over ordered pairs of surviving labels. In a cycle space this applies to the polynomial obtained by retaining a separate variable on each marked edge.

## References

- Truth anchor: `D5/S3/Combinatorics/MarkedBinaryFlows/Elimination.background_eq`
- Truth anchor: `D5/S3/Combinatorics/MarkedBinaryFlows/Elimination.marked_fiber_eq`
- Truth anchor: `D5/S3/Combinatorics/MarkedBinaryFlows/Elimination.weighted_marked_elimination`
