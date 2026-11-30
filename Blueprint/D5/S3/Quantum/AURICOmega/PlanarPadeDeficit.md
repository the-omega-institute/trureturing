# Planar Padé projective deficit

## Abstract

Exact rational comparison of planar Cayley lifts and the first two diagonal Padé steps.

**Theorem 1.1 (Relative planar lift determines the projective deficit).**

Lean statement: `D5/S3/Quantum/AURICOmega/PlanarPadeDeficit.planar_phi_projective_deficit`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/PlanarPadeDeficit.planar_phi_projective_deficit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For nonzero planar seeds (a,b) and (c,d), set s=ac+bd and t=ad−bc. The relative quaternion of their homogeneous Cayley lifts is the lift of (s,t). The deficit 1−κ_proj, where κ_proj is the squared normalized dot product, is (2st)²/(s²+t²)².

The identity follows from Hamilton multiplication of the two planar lifts. Norm multiplicativity and the Gram determinant identity give the positive denominator and the squared imaginary numerator. Exact finite ratio addition then gives the deficit.

**Theorem 1.2 (The first two diagonal Padé steps have an exact rational deficit).**

Lean statement: `D5/S3/Quantum/AURICOmega/PlanarPadeDeficit.pade_one_two_projective_deficit`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/PlanarPadeDeficit.pade_one_two_projective_deficit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At rational input m/n, n positive, the first two seeds are (2n,m) and (12n²−m²,6mn). Their relative seed has s=4n(6n²+m²) and t=m³. Both seeds are nonzero and the general deficit formula applies to their homogeneous lifts.

**Theorem 1.3 (The deficit vanishes exactly at zero input).**

Lean statement: `D5/S3/Quantum/AURICOmega/PlanarPadeDeficit.pade_one_two_deficit_zero_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/PlanarPadeDeficit.pade_one_two_deficit_zero_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The scalar coordinate s of the relative seed is nonzero because n is positive. The ratio denominator is therefore positive. Cross multiplication and integer cancellation show that the squared numerator vanishes precisely when m³ vanishes, which is equivalent to m=0.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/PlanarPadeDeficit.pade_one_two_deficit_zero_iff`
- Truth anchor: `D5/S3/Quantum/AURICOmega/PlanarPadeDeficit.pade_one_two_projective_deficit`
- Truth anchor: `D5/S3/Quantum/AURICOmega/PlanarPadeDeficit.planar_phi_projective_deficit`
