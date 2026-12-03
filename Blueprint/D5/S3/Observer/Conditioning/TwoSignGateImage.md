# The full coefficient body and its deterministic detectors

## Abstract

Which linear and product responses can an instrument realize when it reports a single bit from two signs?

Write the conditional probability of reporting one at signs s,t∈{−1,+1} as m+as+bt+cst. Every four-entry real truth table has this expansion by the inverse Walsh transform. The constant m is its average. Denote the four nonconstant table values as a+b+c, a−b−c, −a+b−c and −a−b+c, and let L be minus their minimum and U be one minus their maximum. Let A(m) mean that all four entries of the full table lie in [0,1]. The predicate B means that each of |a|+|b|, |a|+|c| and |b|+|c| is at most one half.

Write D(m) when every entry is zero or one. The list V(m) has three alternatives. At (a,b,c)=(0,0,0), m can be zero or one. If exactly one coefficient is ±1/2 and the other two are zero, m=1/2. At each corner |a|=|b|=|c|=1/4, the offset is m=1/2−16abc. These cases cover two constant, six pure character, and eight corner truth tables.

**Theorem 1.1 (Exact response coefficients, offset interval, and deterministic cases).**

$$((\exists z A(z)) \Leftrightarrow B) \land (A(m) \Leftrightarrow L\le m\le U) \land (D(m) \Leftrightarrow V(m))$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Conditioning/TwoSignGateImage.coefficient_body` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For the coefficient region, specialize the frozen Walsh identity TwoRegister.potential_le_iff to the signed mass (as+bt+cst)/4 on two signs and threshold 1/2. Its three Walsh moments are a, b and c. The pair differences in the frozen criterion are precisely the inequalities that place every lower offset below every upper offset.

Shifting all four nonconstant values into [0,1] gives precisely L≤m≤U. Existence requires their range to be at most one. Pair differences are twice a sum or difference of two coefficients. For real x,y the larger of |x+y| and |x−y| is |x|+|y|. Grouping the six pair differences gives exactly B. The pair-sum inequalities bound a rhombic dodecahedron. To identify deterministic points, apply the inverse four-entry Walsh transform to each of the sixteen binary tables. Direct substitution recovers each listed table and its offset.

Conditional on each true sign pair (s,t), take the two readout multipliers to be independent, each equal to −1 with probability ε and +1 with probability 1−ε. These conditional probabilities are the same for all four true pairs. Put q=1−2ε. The conditional mean of each multiplier is q, and the conditional product mean is q². Conditional expectation sends the linear terms to q(as+bt) and the product term to q²cst. Projecting B to its linear coefficients gives the diamond |a|+|b|≤1/2, since c=0 realizes every point. Projecting the deterministic list gives only the center, its four axial vertices and the four edge midpoints. In particular random selection between two single-sign channels realizes unequal positive linear coefficients on the same edge. This describes the readout circuitry for any input law.

## References

- Truth anchor: `D5/S3/Observer/Conditioning/TwoSignGateImage.coefficient_body`
- Dependency: [D5/S3/Quantum/Information/RecordWriting/TwoRegister](../../Quantum/Information/RecordWriting/TwoRegister.md)
