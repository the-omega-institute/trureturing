# Joint energy and linewidth bounds for two static shells

## Abstract

Can compactness amplify a compensated shell transfer without limit?

**Definition 1.1 (Surface density and pressure).**

Lean statement: `D5/S3/Geometry/Lorentz/NestedShell/CompensatedDECBounds.surfaceDEC`

*Formalization.* `D5/S3/Geometry/Lorentz/NestedShell/CompensatedDECBounds.surfaceDEC` (`✓ std3`).

*Citation.* Dubravko Horvat and Saša Ilijić (2007). *Gravastar energy conditions revisited*. DOI: [10.1088/0264-9381/24/22/022](https://doi.org/10.1088/0264-9381/24/22/022). URL: <https://arxiv.org/pdf/0707.1636>.

*Commentary.*

Write l and r for the positive incoming and outgoing Schwarzschild roots. The jumps give 4πRσ=l−r and 16πRp=(l−r)(1/(lr)−1). For a positive surface density in a nonnegative-mass vacuum, σ≥|p| is equivalent to lr≥1/5. Dividing out l−r requires positive proper mass.

**Definition 1.2 (Reference configuration).**

Lean statement: `D5/S3/Geometry/Lorentz/NestedShell/CompensatedDECBounds.Pair`

*Formalization.* `D5/S3/Geometry/Lorentz/NestedShell/CompensatedDECBounds.Pair` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Set the inner areal radius to one and let y=R₁/R₂ lie strictly between zero and one. Both shells have positive proper mass and obey the surface condition at the reference point. The central Schwarzschild mass is nonnegative. The inner outgoing root x fixes the outer incoming root w=√(1−y+yx²). Write v for the outer outgoing root.

**Definition 1.3 (Compensated transfer).**

Lean statement: `D5/S3/Geometry/Lorentz/NestedShell/CompensatedDECBounds.energy`

*Formalization.* `D5/S3/Geometry/Lorentz/NestedShell/CompensatedDECBounds.energy` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Add h to the inner proper mass and subtract hx/w from the outer proper mass. The two existing ordinary rest-junction maps then give the exterior mass E(h). Both the radii and the central mass stay fixed. The surface energy condition is imposed at h=0.

**Definition 1.4 (Energy and linewidth).**

Lean statement: `D5/S3/Geometry/Lorentz/NestedShell/CompensatedDECBounds.response`

*Formalization.* `D5/S3/Geometry/Lorentz/NestedShell/CompensatedDECBounds.response` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The first readout is −E″(0)/(1−y). Here 1−y is the difference of reciprocal radii in units of the inner radius. The second divides the first by the inner endpoint lapse xv/w. In a clock model with time-dilated proper decoherence rates, this additional division gives the coefficient normalized by the geometric mean linewidth for coincident transfer intervals.

**Theorem 1.5 (Sharp upper bounds at every radius ratio).**

Lean statement: `D5/S3/Geometry/Lorentz/NestedShell/CompensatedDECBounds.sharp`

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/Lorentz/NestedShell/CompensatedDECBounds.sharp` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Set X=max(1/5,√(max(0,1−4/(5y)))) and W=1−y+yX². Every admissible pair gives E′(0)=0. Its first readout is strictly below 1/W, and its second is at most 1/(XW). One sequence of positive-mass DEC pairs approaches both values. Differentiation of the nested junction gives E″(0)=−(1−y)v/w³. Eliminating the two surface constraints yields x≥X. Choose a flat center, x=X+t(1−X), and v=(1−t)w+t/(5w), with 0<t<1 tending to zero. Both proper masses remain positive and both surface conditions hold. The written evaluation W=max(1−24y/25,1/5) puts the joint universal corner (5,25) at y=5/6. For the written equality classification, xw² increases strictly with x>0. Equality in the second coordinate forces x=X. Positive outer mass and wv≥1/5 force w²>1/5, so equality requires y<5/6 and x=1/5. The inner surface condition then forces a flat center. Conversely every such flat-center pair with 1/(5w)≤v<w attains the second bound. Extending the calculation to two distinct transfer intervals in an arbitrary stack requires their weighted overlap identity. Radial stability, causal equations of state, coherent shell control and dissipation require additional physical hypotheses.

## References

- Truth anchor: `D5/S3/Geometry/Lorentz/NestedShell/CompensatedDECBounds.Pair`
- Truth anchor: `D5/S3/Geometry/Lorentz/NestedShell/CompensatedDECBounds.energy`
- Truth anchor: `D5/S3/Geometry/Lorentz/NestedShell/CompensatedDECBounds.response`
- Truth anchor: `D5/S3/Geometry/Lorentz/NestedShell/CompensatedDECBounds.sharp`
- Truth anchor: `D5/S3/Geometry/Lorentz/NestedShell/CompensatedDECBounds.surfaceDEC`
