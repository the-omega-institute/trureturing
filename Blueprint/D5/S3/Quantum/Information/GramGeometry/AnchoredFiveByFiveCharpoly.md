# Characteristic polynomial at eigenvalue five

## Abstract

The characteristic polynomial of a real five-by-five norm composition with Gram eigenvalue five.

**Theorem 1.1 (The anchored Gram spectrum).**

Lean statement: `D5/S3/Quantum/Information/GramGeometry/AnchoredFiveByFiveCharpoly.ordered_gram_anchored_charpoly`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/GramGeometry/AnchoredFiveByFiveCharpoly.ordered_gram_anchored_charpoly` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Take a finite-output real factor G for two five-dimensional inputs. Assume G preserves the product of squared norms on every real product vector and the raw Gram GᵀG has a unit eigenvector of eigenvalue five. For some q in [0,2], the characteristic polynomial has factors X¹⁴, X−5, (X−2)⁴, (X−(2−q))³ and (X−(2+q))³.

An eleven-column factor with the same output covariance splits its Gram into the eigenvalue-five block and the shifted wedge block. The signed wedge spectrum determines the shifted roots. The rectangular Gram identity supplies fourteen further zero roots. At q = 0 the shifted roots all equal two. At q = 2 the raw Gram has seventeen zero roots.

## References

- Truth anchor: `D5/S3/Quantum/Information/GramGeometry/AnchoredFiveByFiveCharpoly.ordered_gram_anchored_charpoly`
- Dependency: [D5/S3/Quantum/Information/GramGeometry/AnchoredFiveByFiveGram](AnchoredFiveByFiveGram.md)
