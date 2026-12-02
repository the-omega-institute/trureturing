# Recovering ordered spherical legs from the clock and endpoint angle

## Abstract

How much can the legs of an obtuse right spherical route vary within a measured clock and endpoint-angle rectangle?

Let P≥Q be the ordered angular lengths on the two sides of a right spherical route. The clock measures L=P+Q. In a frame centered at the right bend, the endpoints have coordinates (cos P,sin P,0) and (cos Q,0,sin Q), so their dot product is cos P cos Q. The central angle η is its principal arccosine. The theorem takes these scalar observations as its inputs, with π/2<Q≤P<π. Taking P<π gives a minor arc with a unique great-circle plane for the longer leg. At Q=π/2 the angle stays fixed as P varies. In the display h denotes η, below(x,y) means both readings of x are at most those of y, and strict(x,y) adds strict inequality in at least one reading. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7334526376

**Theorem 1.1 (Exact recovery and strict order of the two legs).**

$$\begin{aligned}&D=\operatorname{arccos}(2\operatorname{cos} h-\operatorname{cos} L)\\&(P,Q)=(\frac{L+D}{2},\frac{L-D}{2})\\&\operatorname{below}(x,y)\Rightarrow P_{x}\leq P_{y},\quad Q_{y}\leq Q_{x}\\&\operatorname{strict}(x,y)\Rightarrow P_{x}<P_{y},\quad Q_{y}<Q_{x}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/WrappedGyroscope/SphericalClockInverse.inverse_order` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The product-to-sum formula gives cos(P−Q)=2 cos η−cos L. Thus D=arccos(2 cos η−cos L), and the recovered lengths are (L+D)/2 and (L−D)/2. Ordering chooses a label even as P=Q. Increasing either observed coordinate while the other does not decrease strictly raises the longer leg and strictly lowers the shorter leg. Indeed, cos L increases on this clock branch, and cos η decreases. If either reading increases strictly, the recovered gap D increases strictly, so P increases strictly. If Q increases too, the product of the two negative cosines grows. If Q stays fixed, the strictly smaller cosine of P still makes the product grow. Both cases contradict the order of η, which forces Q to decrease strictly. The signs used here come from both legs being obtuse.

Let two admissible routes l and u realize the lower-left and upper-right data corners. A candidate route belongs to the observation box when both of its readings lie between their corresponding corner readings. The lower-left corner has the smallest P and largest Q. The upper-right corner has the largest P and smallest Q. Write B for the observation box, m for the coordinatewise midpoint of its two extremal routes, and E for maximum-norm error. T is the full rectangle of measured clock and angle pairs, A(x) is the pair measured on x, and optimal(e) means that e has uniform error at most R throughout B.

**Theorem 1.2 (The full observation rectangle and every minimax estimate).**

$$\begin{aligned}&l,u\in B,\quad\forall x\in B\quad P_{l}\leq P_{x}\leq P_{u},\quad Q_{u}\leq Q_{x}\leq Q_{l}\\&\forall x\in B\quad E(m,x)\leq R,\quad R=\frac{W}{2}\\&\forall r\quad(\exists e\quad\forall x\in B\quad E(e,x)\leq r)\Leftrightarrow R\leq r\\&\forall (L,h)\in T\quad\exists! x\in B\quad A(x)=(L,h)\\&R=\frac{P_{u}-P_{l}}{2}\\&\operatorname{optimal}(e)\Leftrightarrow e_1=m_1,\quad Q_{l}-R\leq e_2\leq Q_{u}+R\\&(Q_{u}+R)-(Q_{l}-R)=L_{u}-L_{l}\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/WrappedGyroscope/SphericalClockInverse.sharp_box` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Write W for the larger of the two full coordinate widths, Pᵤ−Pₗ and Qₗ−Qᵤ. The coordinatewise midpoint has error at most R=W/2 in the maximum norm for every admissible candidate. Both extremal routes lie in the box. Any competing estimate lies at distance at least R from one of them, so a uniform bound r is attainable exactly when R≤r. This argument needs only realizability of the two diagonal corners. The competing estimate may be any pair of real coordinates. With L fixed, vary P between L−Qₗ and L−Qᵤ while setting Q=L−P. The angle is continuous along this admissible segment and its endpoint angles bracket the target. The explicit inverse gives uniqueness. The longer leg spans at least as much as the shorter leg because Lᵤ≥Lₗ. Equality at the longer-leg endpoints fixes the first estimate coordinate at its midpoint. The allowable second coordinates form an interval of length Lᵤ−Lₗ, so equal corner clocks yield exactly one optimal estimate.

## References

- Truth anchor: `D5/S3/Geometry/WrappedGyroscope/SphericalClockInverse.inverse_order`
- Truth anchor: `D5/S3/Geometry/WrappedGyroscope/SphericalClockInverse.sharp_box`
