# Adjacent transport with unequal marginal masses

## Abstract

When can two different height histograms arise from displacements of at most one height?

Consider the source and target mass at each successive height of a finite window, denoted by pᵢ and qᵢ. A clock pairing moves mass left by one step, right by one step, or keeps it at its height. Let F be the cumulative source mass minus target mass strictly to the left of a vertex, initially zero. The outgoing flux through its right edge is G=F+pᵢ−qᵢ. Positive flux points right. Conservation forces the signed flux through each cut even when the pairing remains unknown.

**Theorem 1.1 (An exact test using one pass over both histograms).**

$$T(p,q) \Leftrightarrow D(p,q) = 0$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Conditioning/AdjacentClockMarginals.transport_iff_zero_defect` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At each vertex at least max(−F,0) units must leave through its left edge and at least max(G,0) units must leave through its right edge. Subtract pᵢ from their sum to obtain the local capacity deficit. Define D as the largest of these deficits and the absolute terminal flux. T means that a nonnegative tridiagonal transport has the prescribed row and column sums, with both exterior edge flows zero. This includes empty windows and arbitrary real input lists. Feasibility itself enforces nonnegative masses.

For necessity, write u and v for the two directed flows across the preceding edge, and r and l across the next one. Then F=u−v and G=r−l. The compulsory outward masses are bounded by v and r, and v+r cannot exceed the source mass. Both end flows vanish in a finite window, giving zero terminal flux. Conversely send max(G,0) right and max(−G,0) left across the edge. The source mass remaining after its two compulsory outflows is nonnegative and stays on the diagonal. The identity max(G,0)−max(−G,0)=G gives the target mass, and the last edge vanishes.

At equal marginals every F vanishes. All optional exchanges then have the same mass in both directions on their edge. More generally, at fixed nonzero flux every admissible edge pair consists of the two compulsory flows plus a common nonnegative extra amount. The sum of the extra amounts at the two incident edges cannot exceed the remaining diagonal mass. For p=(1,1,0), q=(0,1,1), both successive fluxes equal one and each of the two sources moves one step right. With p=(1,0,0) and q=(0,0,1), the middle vertex lacks the unit mass needed to send onward. Equal total mass alone thus permits an impossible one-step observation. The equal-marginal case provides the path geometry of the 162-exposure clock model. https://github.com/the-omega-institute/trureturing/issues/38584

## References

- Truth anchor: `D5/S3/Observer/Conditioning/AdjacentClockMarginals.transport_iff_zero_defect`
