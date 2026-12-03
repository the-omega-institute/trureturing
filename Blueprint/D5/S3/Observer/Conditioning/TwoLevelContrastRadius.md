# Sharp transport and attained radii around the full contrast circle

## Abstract

How far can the angular fit move under a contrast shift, and when do two endpoints determine it everywhere?

A trial t has a finite retained menu, an assigned role for each address, a prediction shape, a common origin and a real contrast lift c. The two targets on the unit circle are zero and the class of c. Its error E(t) is the maximum retained circular residual, taking zero for an empty menu. U(t,d) moves the origin by half the real lift change and sets the contrast to d. A protocol fixes the roles and allowed pairs of shapes and menus. A radius e is feasible at s if a trial admitted by this protocol has contrast s and error at most e.

**Theorem 1.1 (An attained transport modulus and the full-circle endpoint criterion).**

$$\forall t, d, radiusLaw(t,d,E(t))$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Conditioning/TwoLevelContrastRadius.two_level_fit_radius_endpoints` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first clause bounds the absolute change from E(t) to E(U(t,d)) by the unit-circle norm of the class of (d−c)/2. The second clause attains this bound as a nonnegative increment for every pair of lifts, with an initially exact singleton trial at contrast c. This increase is strictly positive exactly when the lift difference is outside the even integers. The last clause characterizes all protocols for which the attained least feasible radius at every real s equals half the circular distance of s from zero. This holds exactly when zero is feasible at zero contrast and every feasible radius at half contrast is at least one quarter.

The two roles have opposite relative displacements of equal circle norm. The triangle inequality bounds the error change after taking the largest retained residual. Applying the inverse origin shift gives the reverse bound. A zero-role singleton at origin zero attains the full circle norm. Thus a lift change of two has zero effect, while a lift change of three halves has worst increase one quarter.

Represent the target contrast by r between minus one half and one half. Replacing a lift by another representative keeps the feasible set unchanged. Moving a zero fit to r gives an upper bound of |r|/2. Continue an arbitrary fit from r to the half turn on the same side. Its remaining travel in contrast is 1/2−|r|, so the quarter-turn obstruction gives the matching lower bound. Conversely, evaluate the full-circle conclusion at zero and at half contrast.

If the protocol permits a zero shape, that shape at origin zero witnesses the first endpoint condition. The same argument works when a shape is zero only on the retained menu. For example, retain only the last two addresses of the sole admissible shape (1/2,0,0), with roles (0,0,1). Their common predicted value attains the optimum at the midpoint of a shortest arc between the targets. The unretained first entry prevents the shape from being globally zero.

## References

- Truth anchor: `D5/S3/Observer/Conditioning/TwoLevelContrastRadius.two_level_fit_radius_endpoints`
