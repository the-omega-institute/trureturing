# Antipodal minimizers of the labelled throat secant

## Abstract

Which short chord about a fixed midpoint gives the smallest change per unit chord length?

The midpoint of a short circular arc is p=(c,y), with c²+y²=1. The cosine x and positive sine s of its half-angle satisfy x²+s²=1 and x≥0. At a unit direction (u,v), the two labelled outputs are 15|v|/(34+16u) and 15|v|/(34−16u). Form S(p,x,s) by subtracting the two endpoint records coordinate by coordinate, taking the larger absolute difference and dividing by the chord length 2s. Define A(p)=S(p,0,1). Let H denote the preceding unit-circle and half-angle conditions.

**Theorem 1.1 (At fixed midpoint the antipodal endpoints attain the minimum).**

$$H \implies A(p) \le S(p,x,s), A(p) = \frac{240abs(cy)}{900+256c^2}$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Conditioning/LabelledThroatAntipodes.same_midpoint_minimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Reflection of the midpoint across the horizontal axis exchanges the two endpoints in each absolute label difference. Reflection across the vertical axis can also exchange the two labels at both endpoints together. Both operations preserve S. It suffices to take c and y nonnegative. The plus-label denominators at the endpoints are 34+16(cx−ys) and 34+16(cx+ys). Their positive product is D=D₀+1088cx+256x², where D₀=900+256c². At x=0 the two label differences have equal magnitude. Direct evaluation gives A(p)=240yc/D₀.

If c≤x, both endpoint vertical components yx±cs are nonnegative since (yx)²−(cs)²=x²−c². Subtracting the plus-label readings gives a divided difference of 15(34c+16x)/D. Each denominator is at most 50, so this is at least 3c/10, whereas A(p)≤4c/15. If x<c, the endpoint signs differ. The selected divided difference becomes 15y(34x+16c)/(sD). Here (34x+16c)D₀−16cD=x(30600−8704c²−4096cx)≥0. As s≤1, the divided difference again bounds A(p). The arithmetic includes the axis midpoints and the boundary where one endpoint reading is zero.

One can pre-rotate the midpoint and apply the same theorem separately to each labelled pair. Taking their maximum preserves the fixed-midpoint comparison, and all pairs attain their own antipodal value at x=0. A four-output inverse bound still requires optimizing that antipodal maximum over midpoint directions. The underlying model uses the doubled tangent direction and keeps both detector labels. https://github.com/the-omega-institute/trureturing-books/issues/6171#issuecomment-7357440793

## References

- Truth anchor: `D5/S3/Observer/Conditioning/LabelledThroatAntipodes.same_midpoint_minimum`
