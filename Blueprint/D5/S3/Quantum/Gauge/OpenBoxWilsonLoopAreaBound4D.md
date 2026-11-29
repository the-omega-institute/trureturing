# Wilson-loop bounds on four-dimensional open boxes

## Abstract

Rectangular filling area and Wilson-loop bounds in the two-element gauge theory on an open four-dimensional box.

The incidence matrix gives the four geometric boundary links of each plaquette over Z/2Z. A filling has mod-two boundary equal to the sum of the four rectangular side chains. When a side length is zero, the coincident sides cancel.

**Theorem 1.1 (Area of a four-dimensional plaquette filling).**

Lean statement: `D5/S3/Quantum/Gauge/OpenBoxWilsonLoopAreaBound4D.hypercubic_4d_minimal_surface_area_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Gauge/OpenBoxWilsonLoopAreaBound4D.hypercubic_4d_minimal_surface_area_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every filling of an R by T axis-aligned rectangle has at least R T plaquettes. Pairing the boundary with an in-plane link ray forces odd parity in each projected footprint cell. The corresponding fibers are disjoint, so each contributes at least one distinct plaquette. The rectangle filling attains the bound, including when R T is zero.

**Theorem 1.2 (Four-dimensional strong-coupling bound).**

Lean statement: `D5/S3/Quantum/Gauge/OpenBoxWilsonLoopAreaBound4D.strong_coupling_4d_minimal_surface_expansion_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Gauge/OpenBoxWilsonLoopAreaBound4D.strong_coupling_4d_minimal_surface_expansion_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Franz J. Wegner (2014). *Duality in generalized Ising models*. DOI: [10.48550/arXiv.1411.5815](https://doi.org/10.48550/arXiv.1411.5815). URL: <https://arxiv.org/abs/1411.5815v1>.

*Commentary.*

The normalized Wilson expectation divides the parity-inserted Boltzmann sum by the Boltzmann partition function. For every real β the parity expansion expresses this ratio as the prescribed-boundary surface sum divided by the closed-surface sum. Wegner's expansion supplies the closed-surface formula.

For every real β ≥ 0 the expectation is nonnegative and at most the sum of tanh(β)^|M| over all inclusion-minimal fillings M in the box. Every exponent |M| is at least R T. Choose a minimal subfilling of each filling and subtract it to obtain a disjoint closed complement. Addition recovers the original filling, and the weights multiply. Summing over all such pairs bounds the numerator by the product of the minimal and closed sums. The closed sum includes the empty surface and cancels from the bound.

## References

- Truth anchor: `D5/S3/Quantum/Gauge/OpenBoxWilsonLoopAreaBound4D.hypercubic_4d_minimal_surface_area_bound`
- Truth anchor: `D5/S3/Quantum/Gauge/OpenBoxWilsonLoopAreaBound4D.strong_coupling_4d_minimal_surface_expansion_bound`
- Dependency: [D5/S3/Quantum/Gauge/PlanarWilsonLoopAreaLaw](PlanarWilsonLoopAreaLaw.md)
