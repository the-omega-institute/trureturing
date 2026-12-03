# The endpoint criterion for the two-level circle fit

## Abstract

Which endpoint conditions determine the least angular fit radius between two target levels?

Fix any finite address set. A role selects target zero or target c on the unit circle, where c is the real contrast lift of trial t. The trial adds a common origin to its prediction shape. Let E(t) be the maximum retained circle distance, taking zero for an empty menu. The shifted trial U(t,d) moves the origin by (d−c)/2 and uses contrast d. A protocol P fixes the role table and the permitted pairs of shape and retained menu. A radius is feasible when some admitted trial at that contrast has error at most that radius.

Write A(P) if zero is feasible at contrast zero and every feasible radius at contrast one half is at least one quarter. Write L(P,s,r) if r is the attained least feasible radius at contrast s. Write B(P) if L(P,s,s/2) holds for every s in [0,1/2].

**Theorem 1.1 (Half-displacement transport and the exact endpoint criterion).**

$$\forall t,d, E(U(t,d)) \le E(t) + \lvert d-c\rvert/2 \land (\forall P, (A(P) \Leftrightarrow B(P)))$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Conditioning/TwoLevelContrastRadius.two_level_fit_radius_endpoints` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two roles have real relative displacements of opposite sign and the same magnitude after the origin shift. The circle metric bounds either displacement by the absolute lift displacement. The triangle inequality and maximum over the retained menu give the transport inequality. From a zero-radius trial at zero, shifting to s gives error at most s/2. Shifting any fit of radius e at s to one half gives a feasible radius at most e+(1/2−s)/2, so the quarter-turn obstruction forces e≥s/2. Applying the attained-radius conclusion at the two endpoints proves necessity.

For a strict boundary example, permit only the shape (1/2,0,0) on three addresses with roles (0,0,1), and retain exactly the last two addresses. Their predictions coincide at the origin. The triangle inequality gives the lower bound d/2 and the midpoint attains it for d in [0,1/2]. The first address makes the shape globally nonzero.

**Theorem 1.2 (The case of an allowed zero shape).**

$$\forall t,d, E(U(t,d)) \le E(t) + \lvert d-c\rvert/2 \land (\forall P, H(P) \land 0 \le d\le 1/2 \implies L(P,d,d/2))$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Conditioning/TwoLevelContrastRadius.two_level_fit_radius` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here H(P) requires an allowed zero shape with some retained menu and the quarter-turn obstruction at half contrast. Using that shape at origin zero witnesses zero feasibility at contrast zero. The endpoint criterion then gives the corollary.

## References

- Truth anchor: `D5/S3/Observer/Conditioning/TwoLevelContrastRadius.two_level_fit_radius`
- Truth anchor: `D5/S3/Observer/Conditioning/TwoLevelContrastRadius.two_level_fit_radius_endpoints`
