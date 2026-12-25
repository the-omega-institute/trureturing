# Monochrome repeated sector obstruction

## Abstract

Four literal unit quaternion sector frames with both cyclic relative component closures cannot repeat a whole sector Born profile.

**Theorem 1.1 (No repeated sector Born Gram).**

Lean statement: `D5/S3/Quantum/FourierCircuit/MonochromeRepeatedSector.no_repeated_sector`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/FourierCircuit/MonochromeRepeatedSector.no_repeated_sector` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For four triples of unit quaternions, require both complex components of every relative product to satisfy the actual cyclic autocorrelation equation. If their first-component Born data agree in two sectors for every pair, the cubic rephase identities give pairwise intersections of four unit equilateral triangles. Their common vertex permits an actual cube-root rephase, after which four unit quaternions would have all pairwise inner products minus one half. The squared norm of their sum is negative, a contradiction. The triangle intersection idea is adapted from MacGregor, AI proof note of 9 December 2026, with the elementary common-vertex norm contradiction. This theorem assumes literal relative cyclic closure and does not itself assert unrestricted MUB nonexistence.

## References

- Truth anchor: `D5/S3/Quantum/FourierCircuit/MonochromeRepeatedSector.no_repeated_sector`
