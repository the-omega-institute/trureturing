# PositionNonattainment

## Abstract

A Hilbert–Schmidt operator weakly commuting with position vanishes.

**Definition 1.1 (Position Test).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/PositionNonattainment.positionTest`

*Formalization.* `D5/S3/Quantum/Analysis/Wigner/PositionNonattainment.positionTest` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

Position multiplication on Schwartz functions.

**Theorem 1.2 (Position Test apply).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/PositionNonattainment.positionTest_apply`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/PositionNonattainment.positionTest_apply` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

The value of positionTest at x is x times the original Schwartz function at x.

**Definition 1.3 (Position Graph Core).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/PositionNonattainment.positionGraphCore`

*Formalization.* `D5/S3/Quantum/Analysis/Wigner/PositionNonattainment.positionGraphCore` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

The set of pairs consisting of a Schwartz vector in L² and its position multiplication in L².

**Theorem 1.4 (Position graph mem closure).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/PositionNonattainment.position_graph_mem_closure`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/PositionNonattainment.position_graph_mem_closure` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

For every complex L² vector whose product with x lies in L², its graph pair belongs to the closure of the graph on Schwartz vectors.

**Theorem 1.5 (Position commutator extend from schwartz).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/PositionNonattainment.position_commutator_extend_from_schwartz`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/PositionNonattainment.position_commutator_extend_from_schwartz` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

A bounded weak position-commutator pairing established on Schwartz functions extends to every pair in the full first position domain by graph density.

**Theorem 1.6 (Position commuting kernel zero).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/PositionNonattainment.position_commuting_kernel_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/PositionNonattainment.position_commuting_kernel_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

A square-integrable position kernel whose integral operator weakly commutes with position on the full first domain vanishes almost everywhere. Resolvent multiplication determines the kernel away from a null diagonal.

**Theorem 1.7 (Trace one position noncommuting).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/PositionNonattainment.trace_one_position_noncommuting`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/PositionNonattainment.trace_one_position_noncommuting` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

Every trace-class trace-one operator has a nonzero weak position commutator on the full first domain.

**Theorem 1.8 (Trace one commutator numerator pos).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/PositionNonattainment.trace_one_commutator_numerator_pos`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/PositionNonattainment.trace_one_commutator_numerator_pos` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

If a trace-one state has Hilbert–Schmidt weak quadrature-commutator extensions, the sum of their Hilbert–Schmidt squares is strictly positive, by the position noncommutation theorem.

**Theorem 1.9 (Positive trace one purity).**

Lean statement: `D5/S3/Quantum/Analysis/Wigner/PositionNonattainment.positive_trace_one_purity`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Analysis/Wigner/PositionNonattainment.positive_trace_one_purity` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Matthieu Arnhem; Valerio Crescimanna; Giuseppe Patera; Stephan De Bièvre (2026). *Tradeoff between Wigner negativity and decoherence time for cubic Gaussian states*. DOI: [10.48550/arXiv.2610.10073](https://doi.org/10.48550/arXiv.2610.10073). URL: <https://arxiv.org/abs/2610.10073v1>.

*Commentary.*

For a positive trace-one trace-class operator, its square is trace class and its trace has strictly positive real part.

## References

- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/PositionNonattainment.positionGraphCore`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/PositionNonattainment.positionTest`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/PositionNonattainment.positionTest_apply`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/PositionNonattainment.position_commutator_extend_from_schwartz`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/PositionNonattainment.position_commuting_kernel_zero`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/PositionNonattainment.position_graph_mem_closure`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/PositionNonattainment.positive_trace_one_purity`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/PositionNonattainment.trace_one_commutator_numerator_pos`
- Truth anchor: `D5/S3/Quantum/Analysis/Wigner/PositionNonattainment.trace_one_position_noncommuting`
- Dependency: [D5/S3/Quantum/Analysis/NullConeGravity/NullDiamondShearObstruction4D](../NullConeGravity/NullDiamondShearObstruction4D.md)
- Dependency: [D5/S3/Quantum/Analysis/TraceClass/GeneralProduct](../TraceClass/GeneralProduct.md)
- Dependency: [D5/S3/Quantum/Analysis/Wigner/PositionCommutator](PositionCommutator.md)
- Dependency: [D5/S3/Quantum/Analysis/Wigner/ThermalState](ThermalState.md)
