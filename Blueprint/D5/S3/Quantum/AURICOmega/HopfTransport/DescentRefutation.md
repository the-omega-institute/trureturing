# Fixed-axis Hopf descent fails for the §39.13 holonomy

## Abstract

A rational spherical holonomy separates representatives of one fixed-axis Hopf ray.

**Definition 1.1 (Transport along one short edge).**

Lean statement: `D5/S3/Quantum/AURICOmega/HopfTransport/DescentRefutation.edge`

*Formalization.* `D5/S3/Quantum/AURICOmega/HopfTransport/DescentRefutation.edge` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For unit endpoints a and b with b different from −a, compose the point reflection at a with the point reflection at their geodesic midpoint. The expression acts on any ambient quaternion q.

**Definition 1.2 (The fixed-axis descent claim).**

Lean statement: `D5/S3/Quantum/AURICOmega/HopfTransport/DescentRefutation.claim`

*Formalization.* `D5/S3/Quantum/AURICOmega/HopfTransport/DescentRefutation.claim` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The claim asks for a function of the Hopf image of every unit quaternion that recovers its Hopf image after closed transport. The three edges join 1, (3+4i)/5 and (3+4j)/5 in order and then return to 1. On each edge the transport is the composition of the point reflections at the initial point and the geodesic midpoint.

**Theorem 1.3 (The exact counterexample).**

Lean statement: `D5/S3/Quantum/AURICOmega/HopfTransport/DescentRefutation.result`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/AURICOmega/HopfTransport/DescentRefutation.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The input representatives 1 and i have the same Hopf image. Applying the three edge maps gives 1 and (15i+8j)/17. The output Hopf images are i and (161i+240j)/289. A function of the input Hopf image would have to give equal outputs, so no such function exists.

## References

- Truth anchor: `D5/S3/Quantum/AURICOmega/HopfTransport/DescentRefutation.claim`
- Truth anchor: `D5/S3/Quantum/AURICOmega/HopfTransport/DescentRefutation.edge`
- Truth anchor: `D5/S3/Quantum/AURICOmega/HopfTransport/DescentRefutation.result`
