# Terminal tangent comparison for orthogonal endpoints

## Abstract

The signed terminal comparison factors both departures from alignment for paths with orthogonal endpoints.

**Theorem 1.1 (The terminal defects and the exact alignment threshold).**

Lean statement: `D5/S3/Geometry/UnitQuaternions/TerminalTangentBearing.terminal_tangent_bearing`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/TerminalTangentBearing.terminal_tangent_bearing` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take rational unit quaternions x, m, y with x·y=0, using the ordinary scalar-first coordinate dot product. Put p=x·m and q=m·y and assume p,q>−1. For F(a,b,u)=u−(u·b)(a+b)/(1+a·b), compare the direct and two-leg terminal directions by A=F(x,y,y)·F(m,y,F(x,m,y)). The three-lift Gram determinant is 1−p²−q².

Write D=(1+p)(1+q). Then D(1−A)=1−p²−q² and D(1+A)=(1+p+q)². The direct transport of y is −x. The first leg gives y−q(x+m)/(1+p), whose dot with y is 1−q²/(1+p). Substituting in the second transport and pairing with −x gives the factorizations.

At p=q=0 the terminal directions are orthogonal and the squared overlap is zero. The squared overlap is one exactly when the Gram determinant vanishes or p+q=−1. The first branch gives A=1 and the second gives A=−1. With nonzero Gram determinant and |p|,|q|≤1/2, alignment of the terminal lines occurs exactly at p=q=−1/2. The lower bounds on the two leg dots force this equality when their sum is −1.

For a rational radius 0≤e<1 with |p|,|q|≤e, the numerator DA=p+q+pq+p²+q² has absolute value at most 2e+3e² while D≥(1−e)². Hence |A|≤(2e+3e²)/(1−e)². At e=1/16 the signed magnitude is at most 7/45 and the squared overlap is at most 49/2025.

The rays represented by x+m and m+y pass through the midpoints of the two specified short arcs. Their squared norms are 2(1+p) and 2(1+q), and their inner product is 1+p+q. Writing κ for their squared normalized overlap, the identity for D(1+A) therefore gives A=4κ−1. The two midpoint rays recover the signed terminal comparison.

In the real completion with the round Levi-Civita connection, transport along a signed short great-circle arc rotates the tangent component in the arc plane and fixes the orthogonal complement. The rational theorem uses this explicit formula. Choosing each projected leg to be shortest permits consistent consecutive lifts with p,q≥0 and excludes the negative-sum branch. https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7403976185 https://github.com/the-omega-institute/trureturing-books/issues/6142#issuecomment-7404025436

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/TerminalTangentBearing.terminal_tangent_bearing`
