# The best three native settings for an unknown probe orientation

## Abstract

Which three native gates guarantee the largest fourth-moment contrast for an arbitrarily oriented probe?

A gate g=(h,k) consists of two Hurwitz half-units with positive real part and independently signed imaginary components. Pull the pure probe n=(x,y,z) back to h̄ n k, and let w be its j and k coordinates read as one complex number. Write B=438293520, C=979711921 and D=1073283121. In the source calibration the absolute fourth harmonic at this gate is |B Re(w⁴)+C Im(w⁴)|/D. Multiplying by (175392442826/3574557718839)·B/(4D) gives the physical fourth-moment contrast. This nonnegative amplitude uses the measured transverse fourth moment from the calibrated experiment. https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7325190559

For a schedule of three gates, P(n) is the largest of its three physical contrasts. Put Q=x²+y²+z² and g₀=535423030043077792576800/1046952471862851297731608003. Let L mean P(n)≥g₀Q² for every real direction, W mean that the three classes are {0,3,9} or {4,5,7}, and U mean that some nonzero direction has P(n)≤g₀Q². Class numbers refer to the ten signed transverse coordinate pairs modulo a quarter turn. In the first family they are represented by −x+iz, −y, −x−iz. In the second they are −x+iy, −z, −x−iy. Within each family the three classes are distinct, so choosing one gate per class gives a unique unordered schedule. Let T count these schedules.

**Theorem 1.1 (The sharp worst-direction margin and its optimizing schedules).**

$$(L \iff W) \land U \land T = 256$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/NativeQuarticMargin.triple_margin` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a conjugate pair, the raw contrast numerators are |BR+CI| and |BR−CI| with R+iI=(x+iy)⁴. The average of their squares is B²R²+C²I². Since C≥B, at least one reaches B(x²+y²)². The axial readout reaches Bz⁴. The larger of (x²+y²)² and z⁴ is at least Q²/4. Swapping y and z proves the other family's floor. The direction (0,1,1) attains equality after normalization in both families.

Integer Hamilton products at each of the three coordinate axes certify the transverse row pair of every one of the 64 native gates. A quarter turn leaves the fourth power unchanged. For each of the 218 other unordered class triples, one of 16 explicit integer directions gives strictly smaller contrast than the target. Each of the two maximizing families has class multiplicities 4,8,4, giving 128 choices per family. One physical address example uses A=(++−), B=(+−+) and the three gates (A,A),(A,B),(B,B).

For the next statement write Hₐ(v), Hᵦ(v) for the two unnormalized contrast magnitudes. Their zero sets agree with the zero sets of the physical contrast because the calibration scale is positive. The statement asserts the existence of an integral vector v representing a mounting direction.

**Theorem 1.2 (Two native gates always share a blind direction).**

$$v \neq 0 \land H_{a} = H_{b} = 0$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/UnitQuaternions/NativeQuarticMargin.pair_blind` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For transverse coordinates u,v the linear relation 19u+180v=0 makes the fourth harmonic vanish. For each pair of row classes take the cross product of the two corresponding plane normals. If it vanishes, choose a nonzero integral vector perpendicular to the common normal. Direct integer evaluation certifies nonzero norm and both zero readings for every pair. Dividing by the norm gives a unit blind direction by homogeneity.

## References

- Truth anchor: `D5/S3/Geometry/UnitQuaternions/NativeQuarticMargin.pair_blind`
- Truth anchor: `D5/S3/Geometry/UnitQuaternions/NativeQuarticMargin.triple_margin`
- Dependency: [D5/S3/Geometry/UnitQuaternions/HurwitzEndpointMoment](HurwitzEndpointMoment.md)
- Dependency: [D5/S3/Geometry/WrappedGyroscope/SingleCalibrationShell](../WrappedGyroscope/SingleCalibrationShell.md)
