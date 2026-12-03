# The depth-three octant edge-sum frame

## Abstract

The depth-three octant edge-sum frame has an exact square-product histogram and a central integer quaternion product.

Start with the ordered coordinate unit vectors. For an ordered face (a,b,c), set u=a+b, v=b+c and w=c+a. Its ordered children are (a,u,w), (u,b,v), (w,v,c) and (u,v,w). Let F be the ordered list after three subdivisions and let V be the list of distinct integer vertices in F. The construction uses the integer sums directly. The finite question is posed at https://github.com/the-omega-institute/trureturing-requests/issues/1385.

**Definition 1.1 (Universal square edge-norm products).**

$$claim \iff \forall t \in F, \operatorname{IsSquare}\left(\operatorname{A}\left(t\right) \cdot \operatorname{B}\left(t\right)\right) \land \operatorname{IsSquare}\left(\operatorname{B}\left(t\right) \cdot \operatorname{C}\left(t\right)\right) \land \operatorname{IsSquare}\left(\operatorname{C}\left(t\right) \cdot \operatorname{A}\left(t\right)\right)$$

*Formalization.* `D5/S3/Geometry/UnitQuaternions/OctantEdgeSumFrame.claim` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a face t=(a,b,c), write A(t), B(t), C(t) for the squared norms of its three vertices. The claim asks whether all three products are squares in the natural numbers for every face in F.

**Theorem 1.2 (Face counts, positive edge dots and central product).**

$$\begin{aligned}\operatorname{length}\left(F\right) = 64 \land \operatorname{length}\left(V\right) = 45 \land\\N = [1, 2, 5, 6, 10, 13, 14, 18, 21, 22] \land\\\operatorname{P}\left(F\right) = true \land H = [1, 21, 42] \land\\T \in F \land \operatorname{A}\left(T\right) = 22 \land \operatorname{B}\left(T\right) = 22 \land \operatorname{C}\left(T\right) = 22 \land\\Q = (88 \cdot 935, 88 \cdot 8, 88 \cdot 12, 88 \cdot 12) \land\\79475 \cdot (Q_{1}^{2} + Q_{2}^{2} + Q_{3}^{2}) = 32 \cdot Q_{0}^{2}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/OctantEdgeSumFrame.frame_certificate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

N is the increasing list of distinct squared vertex norms. P(F) checks that every face has strictly positive dots on the three edges AB, BC and CA. The three entries of H count faces with all three square edge-norm products, with at least one but fewer than three, and with none, respectively. Each square test uses the natural-number square root.

The central leaf T takes the fourth child at each subdivision. Its three vertices are (2,3,3), (3,2,3) and (3,3,2). For each oriented edge from x to y, the integer quaternion factor has scalar part x·x+x·y and vector part x×y. The product Q multiplies the CA factor on the left of the BC and AB factors, in that order. Its scalar part Q₀ is nonzero, so the last equality gives squared vector length divided by squared scalar part equal to 32/79475. Interpreting the histogram as field degrees requires a theorem relating the edge square tests to round projective transport.

**Theorem 1.3 (An edge with nonsquare product).**

$$\neg claim$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/OctantEdgeSumFrame.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take the first corner at all three subdivisions. The resulting face has vertices (1,0,0), (3,1,0) and (3,0,1). The first two squared norms are 1 and 10, whose product lies strictly between 3² and 4².

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/OctantEdgeSumFrame.claim`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/OctantEdgeSumFrame.frame_certificate`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/OctantEdgeSumFrame.result`
