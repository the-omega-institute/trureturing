# Sharp support of adjacent clock exchanges

## Abstract

How far can unknown exchanges between adjacent heights move a clock reading?

In a uniform window of N heights, multiply the joint probability matrix by N. Its row and column sums are one. If a height may move by at most one, the only entries crossing any cut lie on its single boundary edge. Comparing total row and column mass to the left of that cut shows that the two directed exchange entries there agree. Write their common value as xᵢ. The diagonal at the shared vertex is 1−xᵢ₋₁−xᵢ, with zero exterior edge weights. Every nonnegative choice satisfying these vertex inequalities therefore gives an admissible joint law. For a linear statistic, replacing diagonal mass with these two directed entries changes the identity-coupling reading by a weighted sum of the xᵢ, with the factor 1/N restored for probabilities.

**Theorem 1.1 (Exact support for a first-vertex capacity between zero and one).**

$$0 \le b \le 1 \implies V(b) = B + bG$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Conditioning/PathMatchingClockEnvelope.sharp_path_envelope` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any finite list of real edge weights and first-vertex capacity b between zero and one, V(b) is the largest score of the fractional assignments. A negative first capacity excludes even x=0. A first capacity above one is outside the residual vertex constraint. For instance, with (2,1) and b=2 the recurrence would give three but adjacent unit capacities permit at most two. The empty path has B=G=0. Prepending a weight w to a suffix with coefficients (B,G) gives (B+G,max(0,w−G)). The maximum is attained by taking either zero or the entire available capacity at each edge. In this endpoint construction, starting at b=1 gives only exchange amounts zero or one, with occupied edges disjoint. Other maximizers can be fractional. For example, at full capacity with weights (1,1), the assignment (1/2,1/2) attains the same score one.

If the first exchange is x, its score is wx and the remaining path has first capacity 1−x. Induction gives the greatest remaining score B+(1−x)G. Their sum has slope w−G on the interval from zero to b. A nonpositive slope selects zero, and a positive slope selects b. Ties allow both ends. At full initial capacity the successive residual capacities stay in {0,1}, so the support is attained by a set of disjoint adjacent transpositions.

The edge weights (4,7,4) illustrate why the comparison needs the suffix. At full capacity the first and third edges give eight while taking the middle edge gives seven. At any first capacity b the support is 7+b. Applied to the unknown-pairing waist decoder, the theorem justifies optimizing a fixed signed combination of Fourier observations over the path. The specific Fourier weights, the numerical margin and the 162-exposure readout are supplied by the clock experiment. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7355116605

## References

- Truth anchor: `D5/S3/Observer/Conditioning/PathMatchingClockEnvelope.sharp_path_envelope`
