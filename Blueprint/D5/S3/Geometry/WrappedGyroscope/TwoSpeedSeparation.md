# A two-speed test for coincident gyroscope readings

## Abstract

Which separation between two signed gyroscope readings is guaranteed before their common angular offset is known?

Prepare both gyroscopes with the same initial lab pointer, use torque-free transport at the same constant speed on both routes at each setting along the matched waist paths, and undo the arrival boosts in the same final lab. For a unit marker in the waist tangent plane let δ be the signed Levi–Civita angle difference and η the difference of signed turns. In the displays T denotes the signed turn difference η. The physical calculation gives the relative reading D(g)=δ−gη modulo 2π, where g=Γ−1 is the excess of the Lorentz factor over one. The formal statements start with this affine circular readout. They apply to arbitrary real g, η and gap h, and thus to every pair of physically admissible settings g and g+h. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7313281212

Use the shortest-arc metric on the circle of circumference 2π. Write A=D(g), B=D(g+h), u=hη modulo 2π, and S for the set of possible values of max(dist(A,0),dist(B,0)) as the offset δ ranges over all real angles. A zero reading represents coincidence of the two routes at that setting.

**Theorem 1.1 (Half the wrapped change is the sharp guarantee).**

$$\operatorname{min}\left(S\right) = \frac{\operatorname{dist}\left(u,0\right)}{2}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/WrappedGyroscope/TwoSpeedSeparation.two_speed_minimax` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Subtracting the two signed readings cancels both the initial offset and the starting setting, giving A−B=u. Their two distances from coincidence sum to at least dist(u,0) by the triangle inequality. For sharpness choose a representative r of u in (−π,π] and set δ=gη+r/2. Then A and B are the angles r/2 and −r/2 and have equal distance |r|/2 from zero. This also covers repeated readings, full windings and the tie between semicircles.

For example, if hη=3π/2, the shortest representative is −π/2 and the largest guaranteed reading is π/4. The minimizing offset gives the signed readings −π/4 and π/4. The attainment concerns unrestricted angular offsets. An individual pair of paths has its own geometrically fixed δ.

**Theorem 1.2 (A gap of two forces opposite directions for an odd-quarter-turn difference).**

$$(h=2, \exists k\in \mathbb{Z}, 2T=(2k+1)\pi) \Rightarrow A - B = \pi, \operatorname{min}\left(S\right) = \frac{\pi}{2}$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/WrappedGyroscope/TwoSpeedSeparation.odd_quarter_turn_antipodes` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take h=2 and let 2η=(2k+1)π for any integer k. Then A−B=π on the circle for every δ, so the distance between the signed readings is π. The first result gives the minimum larger deviation from coincidence as π/2. For η=π/2 and g=1, δ=π gives A=π/2 and B=−π/2. These opposite directions become identical if the detector records an unoriented line.

The ideal right-corner waist construction has η among ±π/2 and ±3π/2. Each case obeys the odd-quarter-turn hypothesis. This specializes the circular theorem to the directed pointer and ideal bends of the source protocol. For rounded bends the affine formula applies when each setting has a common constant Lorentz excess on the turns, with the same endpoint boosts and the same geometric offset at both settings. For variable speed the signed-turn integral must be weighted by the local excess; the circular midpoint argument then uses the difference of the two weighted integrals in place of hη. For example, an excess-gap profile 2−x over normalized turn x∈[0,1] and total signed turn π/2 gives step 3π/4 and guarantee 3π/8.

## References

- Truth anchor: `D5/S3/Geometry/WrappedGyroscope/TwoSpeedSeparation.odd_quarter_turn_antipodes`
- Truth anchor: `D5/S3/Geometry/WrappedGyroscope/TwoSpeedSeparation.two_speed_minimax`
