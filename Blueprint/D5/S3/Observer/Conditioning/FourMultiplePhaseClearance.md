# Length of a swept four-multiple clearance window

## Abstract

What proportion of starting phases avoid integer aliases in all four multiples throughout a prescribed forward displacement?

Use one turn as the unit. For tolerance t≥0, let E(t) contain all x in [0,1] with |kx−j| greater than t for every integer j and k=1,2,3,4. Write S(t) for its Lebesgue measure. A scan s specifies t and a forward displacement d≥0. Its readout A(s) is the length of all starting phases x for which the entire closed segment [x,x+d] belongs to E(t). Write P(v)=max(v,0), U=P((1−5t)/4−d), V=P((1−7t)/12−d) and W=P((1−5t)/6−d).

**Theorem 1.1 (The swept length and its pointwise specialization).**

$$\forall s, A(s) = 2(U+V+W) \land S(t) = \frac{5}{6}P(1-5t) + \frac{1}{6}P(1-7t)$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Conditioning/FourMultiplePhaseClearance.clearance_volume` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The fractions of Farey order four are 0, 1/4, 1/3, 1/2, 2/3, 3/4, 1. At neighboring fractions a/q and b/r the determinant qb−ra is one and q+r exceeds four. For any tested k and integer j, the two integer coefficients u=bk−rj and v=qj−ak satisfy k=uq+vr and j=ua+vb. Since k is positive and at most four, one coefficient is positive and the other is nonpositive.

Inside this cell the two endpoint residuals qx−a and b−rx are nonnegative. The form kx−j is u times the first minus v times the second. Its absolute value is at least the smaller endpoint residual. The endpoints themselves are among the tested forms. The passing interval therefore runs from (a+t)/q to (b−t)/r with endpoints excluded, and has length P(1−(q+r)t)/(qr).

For a whole segment starting in one passing cell, crossing the right Farey endpoint would test an integer residual of zero. Thus its far end remains in the initial cell; conversely an interval contains the full segment whenever it contains both endpoints. Each cell contributes its positive remaining width after removing d. Reflection pairs the six widths into the three terms U,V,W. At zero displacement, four cells have denominator sum five with total coefficient 5/6, and two have denominator sum seven with total coefficient 1/6. Their interiors are disjoint, including when a passing interval becomes empty.

## References

- Truth anchor: `D5/S3/Observer/Conditioning/FourMultiplePhaseClearance.clearance_volume`
