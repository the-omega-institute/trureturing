# Sharp endpoint limits of the violation fraction

## Abstract

Sharp endpoint limits of the violation fraction.

**Theorem 1.1 (Two explicit wedge bounds).**

$$0<c\le1/8\implies3c^4/(4(1-c)^2)\le P(c)\le3c^4/(4(1-c)^2(1-c-c^2)^2)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Endpoints.violation_small_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here P denotes the strict violation fraction and e equals one minus the left support endpoint A. For positive concurrence at most one eighth, the violating wedge is squeezed between two straight wedges. Their areas are quadratic in their widths, which are both of order the square of concurrence.

**Theorem 1.2 (Quartic onset).**

$$c\to0^+\implies P(c)/c^4\to3/4$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Endpoints.violation_quartic_limit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Divide both wedge bounds by the fourth power of concurrence and take the right limit at zero.

**Theorem 1.3 (Cubic error in the centroid wedge).**

$$0\le c<1,1\le B,0\le e\le1/9\implies3e^2/2-27e^3\le(1-P(c))(1-c)^2/12\le3e^2/2$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Endpoints.saturation_area_bounds` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Truncate the straight wedge by a width quadratic in the gap from the lower support endpoint. The truncated wedge fits inside the disk and the removed area is at most cubic in that gap.

**Theorem 1.4 (Quadratic approach to saturation).**

$$c\to cstar^-\implies(1-P(c))/(cstar-c)^2\to16/(1-cstar)^2$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Endpoints.violation_saturation_limit` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The gap from the lower support endpoint is linear in the concurrence deficit. Normalize the remaining area and divide by the squared deficit to obtain the left limit.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Endpoints.saturation_area_bounds`
- Truth anchor: `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Endpoints.violation_quartic_limit`
- Truth anchor: `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Endpoints.violation_saturation_limit`
- Truth anchor: `D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Endpoints.violation_small_bounds`
- Dependency: [D5/S3/Quantum/Entanglement/BellDiagonalCHSH/Violation](Violation.md)
