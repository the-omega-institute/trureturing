# Area transport between Bell corners

## Abstract

Area transport between Bell corners.

**Theorem 1.1 (The positive concurrence planes).**

$$c>0\implies(physical\land C=c\land p(j)=maxWeight)\iff(x\ge c\land y\ge c\land z\ge c\land x+y+z=1+2c)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/CornerTransport.signed_slice_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The paired sign changes permute the Bell weights and carry the same unsigned triangle onto each signed corner.

**Theorem 1.2 (Orthonormal coordinates).**

$$(X(p)-X(q))^2+(Y(p)-Y(q))^2=(x(p)-x(q))^2+(y(p)-y(q))^2+(z(p)-z(q))^2$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/CornerTransport.intrinsic_distance_sq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The squared distance in these coordinates equals the squared Euclidean distance along the signed concurrence plane.

**Theorem 1.3 (The constant area factor).**

$$V(intrinsic(E))=\sqrt3V(E)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/CornerTransport.volume_intrinsic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two orthonormal plane coordinates have Jacobian of absolute value square root of three relative to the first two unsigned correlations.

**Theorem 1.4 (Area preservation under paired sign changes).**

$$V(signedSublevel(j,c,R))=V(sublevel(c,R))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/CornerTransport.signed_sublevel_area` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Changing the signs preserves both the squared score and the chart area.

**Theorem 1.5 (The Euclidean area ratio).**

$$F(c,R)=V(intrinsic(sublevel(c,R)))/V(intrinsic(S))$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/CornerTransport.cdf_eq_intrinsic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The constant Gram factor cancels in the normalized sublevel probability.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/CornerTransport.cdf_eq_intrinsic`
- Truth anchor: `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/CornerTransport.intrinsic_distance_sq`
- Truth anchor: `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/CornerTransport.signed_slice_iff`
- Truth anchor: `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/CornerTransport.signed_sublevel_area`
- Truth anchor: `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/CornerTransport.volume_intrinsic`
- Dependency: [D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Distribution](Distribution.md)
