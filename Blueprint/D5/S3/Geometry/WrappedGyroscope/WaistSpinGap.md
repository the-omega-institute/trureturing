# A common pointer distinguishes matched one-turn and two-turn routes

## Abstract

How does one common tangent pointer separate the two clock-matched routes on a round waist?

Prepare the same unit tangent vector on both routes and compare the endpoint readings with parallel transport on the direct geodesic. For the spherical spin coordinates of either route write x for the scalar component and y for the absolute vertical component. Their common radius is cos(D/2), where D is the shared endpoint distance. The unsigned rotation relative to the direct path is E(x,y)=2 atan(y/x). The product formulas for those coordinates are the geometric input. The source derives them from an oriented moving frame along the great-circle legs. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7313026427

For s=(x,y) and t=(u,v), let Q mean x,u>0, y,v≥0 and x²+y²=u²+v². Set d(x,y)=x−y.

**Theorem 1.1 (Ordering the spin angle on an equal-radius positive quadrant).**

$$Q \Rightarrow (\operatorname{E}\left(t\right) < \operatorname{E}\left(s\right) \iff \operatorname{d}\left(s\right) < \operatorname{d}\left(t\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/WrappedGyroscope/WaistSpinGap.equal_radius_angle_order` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If d(s)<d(t), then x<u and y>v, since a simultaneous increase or decrease of both components would change the radius. It follows that v/u<y/x. Arctangent is strictly increasing. Equality of the component differences on a common circle in this quadrant forces the two coordinate pairs to coincide, which gives the converse as well.

Measure all legs in half-angle radians. For the one-turn route s=(cos p cos q, sin p sin q). For the two-turn route write σ=+1 or −1, and take t=(cos b cos(a−σc), sin b |sin(a+σc)|). The hypothesis H requires positive a,b,c,p,q, length p+q=a+b+c<π/2, and the common endpoint condition cos(2p)cos(2q)=cos(2a)cos(2b)cos(2c)+σ sin(2a)sin(2c). The latter equates the cosine of the great-circle endpoint distance in the two constructions.

**Theorem 1.2 (Strict comparison for either signed two-turn route under H).**

$$H \Rightarrow \operatorname{E}\left(t\right) < \operatorname{E}\left(s\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/WrappedGyroscope/WaistSpinGap.waist_spin_strict` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Double-angle identities give twice the squared radius of each spin pair as one plus its endpoint cosine. Thus H supplies the common radius in the first theorem. For s the component difference is cos(a+b+c). For σ=+1 the increase d(t)−d(s) is 2 cos b sin a sin c. For σ=−1 it is sin b times [sin(a+c)−|sin(a−c)|]. The first expression is positive and both bounds −sin(a+c)<sin(a−c)<sin(a+c) follow from positivity of sin a cos c and cos a sin c. Both mirrors therefore have E(t)<E(s).

For example, choose a=c=π/24 and b=π/4 with σ=+1. Then p+q=π/3 and the endpoint cosine is sin²(π/12). Along q=π/3−p the one-turn endpoint cosine varies continuously from −1/2 at p=0 to 1/4 at p=π/6. Since 0<sin²(π/12)<1/4, there is a matched positive-leg one-turn route. Observing the common pointer at the shared endpoint distinguishes those routes even when their total travel times agree.

## References

- Truth anchor: `D5/S3/Geometry/WrappedGyroscope/WaistSpinGap.equal_radius_angle_order`
- Truth anchor: `D5/S3/Geometry/WrappedGyroscope/WaistSpinGap.waist_spin_strict`
