# The paper, proof of Lemma lem:circuit: the clause sum Φ

## Abstract

The paper, proof of Lemma lem:circuit: the clause sum Φ

**Theorem 1.1 (lem_circuit_phi).**

Lean statement: `D5/S3/Combinatorics/AlgebraicComplexity/Paper/CircuitPhi.lem_circuit_phi`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AlgebraicComplexity/Paper/CircuitPhi.lem_circuit_phi` (`✓ std3`). ∎

*Citation.* Claude (Anthropic) (2026). *VP ≠ VNP over every field*. URL: <https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/paper.pdf>.

*Commentary.*

**Paper: proof of Lemma lem:circuit, Φ.** A clause sum with at most 1600 B⁹ literals, weights that are constants or variables, degree at most N, and the automaton's value at the code of every word of fewer than N symbols: what the proof uses of Φ. ("It has degree at most n, and at the code of a word it takes that word's value ... This has v^O(1) literals.") B is the sum of the numbers of steps, places, states, symbols and tapes. That Φ is the printed sum over words is not stated.

## References

- Truth anchor: `D5/S3/Combinatorics/AlgebraicComplexity/Paper/CircuitPhi.lem_circuit_phi`
- Dependency: [D5/S3/Combinatorics/AlgebraicComplexity/Nc/RunMn](../Nc/RunMn.md)
- Dependency: [D5/S3/Combinatorics/AlgebraicComplexity/Paper/Flat](Flat.md)
