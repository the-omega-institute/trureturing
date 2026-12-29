# Exact bridge from parity-class win bounds to all classical shared-random strategy values.

## Abstract

Exact bridge from parity-class win bounds to all classical shared-random strategy values.

**Definition 1.1 (Strategy).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/HypercubeRendezvousClassicalOptimum.Strategy`

*Formalization.* `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/HypercubeRendezvousClassicalOptimum.Strategy` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An arbitrary complete table from five-bit vertices to two-coordinate moves.

**Definition 1.2 (winCount).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/HypercubeRendezvousClassicalOptimum.winCount`

*Formalization.* `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/HypercubeRendezvousClassicalOptimum.winCount` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Count ordered promised inputs where the two deterministic tables satisfy the published disjoint-union winning predicate.

**Theorem 1.3 (witness_attains).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/HypercubeRendezvousClassicalOptimum.witness_attains`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/HypercubeRendezvousClassicalOptimum.witness_attains` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

There is a pair of complete legal deterministic response tables with exactly 72 wins on the 160 ordered promised inputs.

**Theorem 1.4 (deterministic_upper_of_fiberBound).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/HypercubeRendezvousClassicalOptimum.deterministic_upper_of_fiberBound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/HypercubeRendezvousClassicalOptimum.deterministic_upper_of_fiberBound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A universal bound of 36 wins per parity class implies at most 72 wins for every pair of full deterministic response tables.

**Definition 1.5 (deterministicBox).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/HypercubeRendezvousClassicalOptimum.deterministicBox`

*Formalization.* `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/HypercubeRendezvousClassicalOptimum.deterministicBox` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The correlation is one at the prescribed pair of table entries and zero otherwise.

**Definition 1.6 (StrategyPair).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/HypercubeRendezvousClassicalOptimum.StrategyPair`

*Formalization.* `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/HypercubeRendezvousClassicalOptimum.StrategyPair` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A pair of local complete response tables.

**Definition 1.7 (IsClassical).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/HypercubeRendezvousClassicalOptimum.IsClassical`

*Formalization.* `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/HypercubeRendezvousClassicalOptimum.IsClassical` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The correlation is a mixture over all pairs of deterministic tables, with nonnegative real weights summing to one. Any input-independent shared or local randomness induces these weights by sampling the full tables before the inputs.

**Definition 1.8 (classicalValues).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/HypercubeRendezvousClassicalOptimum.classicalValues`

*Formalization.* `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/HypercubeRendezvousClassicalOptimum.classicalValues` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The real values of correlations satisfying IsClassical, evaluated by the same uniform value function as the quantum game.

**Theorem 1.9 (maximum_of_fiberBound).**

Lean statement: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/HypercubeRendezvousClassicalOptimum.maximum_of_fiberBound`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/HypercubeRendezvousClassicalOptimum.maximum_of_fiberBound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Given the universal 36-win bound in one parity class, the greatest element of classicalValues is 9/20.

## References

- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/HypercubeRendezvousClassicalOptimum.IsClassical`
- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/HypercubeRendezvousClassicalOptimum.Strategy`
- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/HypercubeRendezvousClassicalOptimum.StrategyPair`
- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/HypercubeRendezvousClassicalOptimum.classicalValues`
- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/HypercubeRendezvousClassicalOptimum.deterministicBox`
- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/HypercubeRendezvousClassicalOptimum.deterministic_upper_of_fiberBound`
- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/HypercubeRendezvousClassicalOptimum.maximum_of_fiberBound`
- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/HypercubeRendezvousClassicalOptimum.winCount`
- Truth anchor: `D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/HypercubeRendezvousClassicalOptimum.witness_attains`
- Dependency: [D5/S3/Quantum/Entanglement/HypercubeRendezvousQuantumGap](../../HypercubeRendezvousQuantumGap.md)
- Dependency: [D5/S3/Quantum/Entanglement/RendezvousFiveTwo/Classical/RendezvousClassicalFiber](RendezvousClassicalFiber.md)
