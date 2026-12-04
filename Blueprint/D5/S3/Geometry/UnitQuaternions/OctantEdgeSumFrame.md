# The depth-three octant edge-sum frame

## Abstract

A depth-three corner edge has nonsquare squared-norm product.

Start with the ordered coordinate unit vectors. For an ordered face (a,b,c), set u=a+b, v=b+c and w=c+a. Its ordered children are (a,u,w), (u,b,v), (w,v,c) and (u,v,w). Let F be the ordered list after three subdivisions and let V be the list of distinct integer vertices in F. The construction uses the integer sums directly. The finite question is posed at https://github.com/the-omega-institute/trureturing-requests/issues/1385.

**Definition 1.1 (Universal square edge-norm products).**

$$claim \iff \forall t \in F, \operatorname{IsSquare}\left(\operatorname{A}\left(t\right) \cdot \operatorname{B}\left(t\right)\right) \land \operatorname{IsSquare}\left(\operatorname{B}\left(t\right) \cdot \operatorname{C}\left(t\right)\right) \land \operatorname{IsSquare}\left(\operatorname{C}\left(t\right) \cdot \operatorname{A}\left(t\right)\right)$$

*Formalization.* `D5/S3/Geometry/UnitQuaternions/OctantEdgeSumFrame.claim` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a face t=(a,b,c), write A(t), B(t), C(t) for the squared norms of its three vertices. The claim asks whether all three products are squares in the natural numbers for every face in F.

**Theorem 1.2 (An edge with nonsquare product).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/OctantEdgeSumFrame.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take the first corner at all three subdivisions. The resulting face has vertices (1,0,0), (3,1,0) and (3,0,1). The first two squared norms are 1 and 10, whose product lies strictly between 3² and 4².

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/OctantEdgeSumFrame.claim`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/OctantEdgeSumFrame.result`
