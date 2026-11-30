# Unbiased rounding between adjacent real levels

## Abstract

Among all draws from a finite real grid with a fixed mean between neighboring levels, their two-point mixture uniquely minimizes squared error on the grid.

**Definition 1.1 (Mean squared rounding error).**

Lean statement: `D5/S3/Topology/Measures/UnbiasedGapVariance.squaredError`

*Formalization.* `D5/S3/Topology/Measures/UnbiasedGapVariance.squaredError` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a finite set G of real levels, sum p(y) times the squared distance from y to x. When the grid weights are nonnegative with total one and mean x, this sum is the conditional variance at x.

**Definition 1.2 (The neighboring two-point law).**

Lean statement: `D5/S3/Topology/Measures/UnbiasedGapVariance.adjacent`

*Formalization.* `D5/S3/Topology/Measures/UnbiasedGapVariance.adjacent` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The lower level a receives (b−x)/(b−a), the upper level b receives (x−a)/(b−a), and every other level receives zero. At either endpoint the draw is deterministic.

**Definition 1.3 (The shared-phase quadratic reading).**

Lean statement: `D5/S3/Topology/Measures/UnbiasedGapVariance.sharedSquare`

*Formalization.* `D5/S3/Topology/Measures/UnbiasedGapVariance.sharedSquare` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The polynomial F(x)=(16x−8x²)/9 is defined on the full real line. In the paired octant experiment, x=sin²θ is a transverse fraction in [0,1], and each sampled register level also belongs to [0,1]. At each fixed phase θ, draw a register level Y with conditional mean x. Both routes share θ and the realized Y. Conditional on θ and on each realized Y, average all sixteen ordered tetrahedral input/detector direction pairs with weight 1/16 each. For each observed y, one may enumerate all sixteen settings, or draw the direction pair uniformly and independently of the rounding draw at each fixed phase.

For the paths i→k and i→j→k, parallel transport sends the starting tangent j to j and −i at k. At level y prepare the pure unit spinors qD=αk+βj and qB=αk−βi with β²=y and α²=1−y. Their vector coordinates are (0,β,α) and (−β,0,α). The pure-spinor action has matrix 2qqᵀ−I. Subtracting the two matrices gives D with diagonal (−2y,2y,0) and entries 2αβ at positions 13,31,23,32, with every other entry zero. Each tetrahedral sign vector has coordinate product +1. The four vectors have second-moment matrix I under uniform sampling since each coordinate has square one and each off-diagonal product averages to zero. The normalized signed contrast for the pair u,v is uᵀDv/3. Averaging its square under the sixteen equal weights therefore gives the squared Frobenius norm of D divided by nine, namely (8y²+16y(1−y))/9=F(y). This value holds for either sign of αβ. A common orthogonal change of the input or detector frame preserves that norm.

The ideal mean squared difference of the signed readings is F(x), the rounded mean is the conditional expectation of F(Y), and their difference is eight ninths of the conditional variance of Y. The experiment and its derivation are recorded at https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7292037512.

**Theorem 1.4 (The sharp conditional variance and the unique minimizing law).**

$$\forall G \in \mathit{FiniteRealGrids},\; \forall p \in R \to R,\; \forall x \in R,\; \forall a \in R,\; \forall b \in R,\; \left(a < b \land \left(a \in G \land \left(b \in G \land \left(\left(\forall y \in G,\; y \le a \lor b \le y\right) \land \left(a \le x \land \left(x \le b \land \left(\left(\forall y \in G,\; 0 \le \operatorname{p}\left(y\right)\right) \land \left(\sum_{y \in G}(\operatorname{p}\left(y\right)) = 1 \land \sum_{y \in G}(\operatorname{p}\left(y\right) \cdot y) = x\right)\right)\right)\right)\right)\right)\right)\right) \Rightarrow \left(\operatorname{squaredError}\left(G, p, x\right) = \left(x - a\right) \cdot \left(b - x\right) + \sum_{y \in G}(\operatorname{p}\left(y\right) \cdot \left(y - a\right) \cdot \left(y - b\right)) \land \left(\left(x - a\right) \cdot \left(b - x\right) \le \operatorname{squaredError}\left(G, p, x\right) \land \left(\left(\operatorname{squaredError}\left(G, p, x\right) = \left(x - a\right) \cdot \left(b - x\right) \Leftrightarrow \left(\forall y \in G,\; \operatorname{p}\left(y\right) = \operatorname{adjacent}\left(a, b, x, y\right)\right)\right) \land \left(\operatorname{sharedSquare}\left(x\right) - \sum_{y \in G}(\operatorname{p}\left(y\right) \cdot \operatorname{sharedSquare}\left(y\right)) = \frac{8}{9} \cdot \operatorname{squaredError}\left(G, p, x\right) \land \left(\left(\forall y \in R,\; 0 \le \operatorname{adjacent}\left(a, b, x, y\right)\right) \land \left(\sum_{y \in G}(\operatorname{adjacent}\left(a, b, x, y\right)) = 1 \land \left(\sum_{y \in G}(\operatorname{adjacent}\left(a, b, x, y\right) \cdot y) = x \land \operatorname{squaredError}\left(G, \operatorname{adjacent}\left(a, b, x\right), x\right) = \left(x - a\right) \cdot \left(b - x\right)\right)\right)\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Measures/UnbiasedGapVariance.optimal_unbiased_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let a and b be consecutive points of G with a<b and a≤x≤b. No restriction on the spacing elsewhere is needed. Subtracting the affine chord of the square leaves the product (y−a)(y−b), which is nonnegative at every grid point and positive away from a and b.

After averaging, this product gives the precise excess over (x−a)(b−x). Equality forces zero mass at every other level. The total mass and the prescribed mean then fix both endpoint probabilities. Conversely these weights are nonnegative, sum to one, have mean x, and attain the bound. Uniqueness concerns the values of the weights on G.

For the specified quadratic reading, the ideal value minus the mean reading after the draw is exactly eight ninths of the conditional variance. Its least loss at x is therefore eight ninths of (x−a)(b−x).

## References

- Truth anchor: `D5/S3/Topology/Measures/UnbiasedGapVariance.adjacent`
- Truth anchor: `D5/S3/Topology/Measures/UnbiasedGapVariance.optimal_unbiased_gap`
- Truth anchor: `D5/S3/Topology/Measures/UnbiasedGapVariance.sharedSquare`
- Truth anchor: `D5/S3/Topology/Measures/UnbiasedGapVariance.squaredError`
