# Composition of polynomial many-one reductions

## Abstract

Composition of polynomial many-one reductions.

Reduction transitivity composes total deterministic polynomial transducers and the two all-word membership equivalences. NP-hardness and completeness transfer consume that composition theorem; they supply no new SAT premise.

**Theorem 1.1 (PolyRed.trans).**

Lean statement: `D5/S0/Computability/BinaryMachine/Reductions.trans`

*Proof.* Machine-checked in Lean as `D5/S0/Computability/BinaryMachine/Reductions.trans` (`✓ std3`). ∎

*Citation.* RBarish-UTokyo (2026). *NPCompleteness-Lean4 finite binary machine and composition source*. URL: <https://github.com/RBarish-UTokyo/NPCompleteness-Lean4/tree/3e603e795b44fedcf7d6dd65b7d1e30547ead925>.

*Commentary.*

The machine and complexity predicates come from the attributed source. The local proof translates both directions of the reduction predicate and applies the composition theorem from OmegaMath.Computability.ManyOne. See docs/reports/licenses/RBarishBinaryMachine.md for source and license details.

## References

- Truth anchor: `D5/S0/Computability/BinaryMachine/Reductions.trans`
- Dependency: [D5/S0/Computability/BinaryMachine/Composition](Composition.md)
