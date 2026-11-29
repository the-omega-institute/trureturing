# Wilson-loop bounds on finite-dimensional open boxes

## Abstract

Sharp rectangular filling area and Wilson-loop bounds in the two-element gauge theory on finite open boxes.

The incidence matrix gives the four geometric boundary links of each plaquette over Z/2Z. A filling has mod-two boundary equal to the sum of the four rectangular side chains. The rectangle supplies two ordered coordinate axes and fit conditions so its cells lie in the box. Transverse widths may be zero. The proof uses the open box ray test for boundary parity and finite sums over binary chains.

The open-box geometry and binary surface expansion come from the original [Wilson-loop formalization and its contributors](https://github.com/the-omega-institute/trureturing/pull/34647).

**Theorem 1.1 (Minimum area of a rectangular plaquette filling).**

Lean statement: `D5/S3/Quantum/Gauge/OpenBoxWilsonLoopAreaBound4D.rectangle_filling_minimum_area`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Gauge/OpenBoxWilsonLoopAreaBound4D.rectangle_filling_minimum_area` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every filling with the prescribed boundary of an R by T axis-aligned rectangle has at least R T plaquettes. Pairing the boundary with an in-plane link ray forces odd parity in each projected footprint cell. The fibers are disjoint, so each contributes a distinct plaquette. The canonical filling has the prescribed boundary and exactly R T plaquettes.

The boundary condition is necessary. For a unit rectangle the zero chain has zero boundary and empty support, so it would violate 1 ≤ 0 if it were counted as a filling. Directly counting the boundary links gives this example on the open box with widths (1, 1, 0, 0). When either side length is zero, coincident sides cancel and the canonical filling is the zero chain.

**Theorem 1.2 (Strong-coupling bound on the Wilson expectation).**

Lean statement: `D5/S3/Quantum/Gauge/OpenBoxWilsonLoopAreaBound4D.strong_coupling_minimal_surface_expansion_bound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Gauge/OpenBoxWilsonLoopAreaBound4D.strong_coupling_minimal_surface_expansion_bound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Franz J. Wegner (2014). *Duality in generalized Ising models*. DOI: [10.48550/arXiv.1411.5815](https://doi.org/10.48550/arXiv.1411.5815). URL: <https://arxiv.org/abs/1411.5815v1>.

*Commentary.*

The normalized Wilson expectation divides the parity-inserted Boltzmann sum by the Boltzmann partition function. For every real β the parity expansion expresses this ratio as the prescribed-boundary surface sum divided by the closed-surface sum. Wegner's expansion supplies the closed-surface formula.

For every real β ≥ 0 the expectation is nonnegative and at most the sum of tanh(β)^|M| over all inclusion-minimal fillings M in the box. Choose an inclusion-minimal subfilling of each filling and subtract it to obtain a disjoint closed complement. Addition recovers the original filling, and the weights multiply. Summing over all such pairs bounds the numerator by the corresponding filtered pair sum. Dividing by the closed-surface sum gives the normalized filtered bound, and enlarging the filtered pair sum with nonnegative weights recovers the original minimal-filling sum bound. The closed sum includes the empty surface and is at least one for nonnegative coupling. Every exponent |M| is at least R T independently of β.

On the box with widths (1, 1, 1, 0), the empty chain and the six-face cube boundary are the two closed chains. A unit face and the other five faces are the two fillings of its perimeter, and both are inclusion-minimal. Only the empty closed chain is disjoint from either filling. With t = tanh(β), the expectation and the normalized filtered sum both equal (t + t^5)/(1 + t^6) for all real β. The unfiltered upper bound is t + t^5, strictly larger at β > 0. The chain sets, support sizes, formulas and strict inequality were checked in Lean as specializations.

The restriction β ≥ 0 is necessary for uniform nonnegativity. The open box with widths (1, 1, 0, 0) has four vertices, four links and one plaquette. For its unit rectangle the empty chain is the unique closed surface and the single plaquette is the unique perimeter filling. The surface ratio is therefore tanh(β)/1 for all real β, negative for every β < 0 and equal to both upper bounds for every β ≥ 0. Lean checks the filling sets, weights and sign for this specialization.

At β = 0 every nonempty surface has zero weight. For positive area the expectation and both upper bounds are zero. At zero area the only inclusion-minimal filling is the empty chain, the expectation is one for every real β, and both upper bounds at nonnegative coupling are one. Lean checks these cases using the rectangular area theorem, positivity of the Boltzmann partition function, and the two upper bounds.

## References

- Truth anchor: `D5/S3/Quantum/Gauge/OpenBoxWilsonLoopAreaBound4D.rectangle_filling_minimum_area`
- Truth anchor: `D5/S3/Quantum/Gauge/OpenBoxWilsonLoopAreaBound4D.strong_coupling_minimal_surface_expansion_bound`
- Dependency: [D5/S3/Quantum/Gauge/PlanarWilsonLoopAreaLaw](PlanarWilsonLoopAreaLaw.md)
- Dependency: [D5/S3/Quantum/Semigroups/WuQubitSharpTwoRigidity](../Semigroups/WuQubitSharpTwoRigidity.md)
