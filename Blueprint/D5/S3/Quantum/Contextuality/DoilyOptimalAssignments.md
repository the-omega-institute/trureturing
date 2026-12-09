# Quantum Geometry §10.4.2. Optimal assignments in the Pauli doily

## Abstract

Every ruling is the exact violated set of 32 labeled assignments in the single Pauli doily.

**Theorem 1.1 (Attainable mismatch patterns and optimal labeled valuations).**

$$\forall (s: Bits\left(15\right)), Classification\left(s, mismatch\left(s\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Contextuality/DoilyOptimalAssignments.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Axel Muller; Metod Saniga; Alain Giorgetti; Henri de Boutray; Frédéric Holweck (2022). *Multi-qubit doilies: enumeration for all ranks and classification for ranks four and five*. DOI: [10.1016/j.jocs.2022.101853](https://doi.org/10.1016/j.jocs.2022.101853). URL: <https://arxiv.org/abs/2206.03599v2>.

*Acknowledgement.* Zhengyu Li; Amandeep Gupta; Vijay Ganesh (2026). *The Four-Qubit Hyperbolic Quadric Has Contextuality Degree 315*. DOI: [10.48550/arXiv.2610.26465](https://doi.org/10.48550/arXiv.2610.26465). URL: <https://arxiv.org/html/2610.26465v1>.

*Commentary.*

Label the points by the fifteen edges of K6 and the contexts by its fifteen perfect matchings. A cut into two triples gives the grid of its six crossing matchings. Fixing a vertex on the indexed side identifies the ten unordered cuts. The two rulings of each grid consist of three pairwise edge-disjoint matchings each.

Let A sum point bits along each matching and let G sum context bits over each grid. Each point occurs an even number of times in every grid, so GA = 0. The checked binary splittings give ker G = im A and five free coordinates for ker A. The point space is the product of ker G and this five-bit space. Consequently ker G has size 1024. For Gs = 1, translation by s identifies the grid-odd vectors with ker G. Every such vector is s + Ax, and translation by any one preimage identifies its entire fiber with ker A, of size 32.

Every grid has a positive odd count of missed contexts. Each missed context contributes to four grid counts, so at least three must be missed. At weight three, the twelve incidences give one grid with three misses and nine with one. Two intersecting matchings would force two grids to contain all three misses. Thus the three missed matchings form a ruling. Conversely each pair in a ruling shares only its ruling's grid. The remaining nine incidences go one apiece to the other nine grids. Every ruling is therefore grid-odd and is attained. Its grid is uniquely determined, so the twenty distinct rulings give 640 labeled optimal valuations.

In the standard two-qubit model, label the five edges incident with vertex 5 by XI, YI, ZX, ZY and ZZ in vertex order. The other edge labels are sums of their endpoints' binary labels. Distinct labels pair to zero exactly for disjoint edges. The perfect matchings identify exactly the nonzero isotropic triples. The canonical Pauli triple-product identity gives three negative contexts in this labeling. Their sign vector has odd parity in each grid. A change of representative signs by t co-switches the valuation to x + t and the context signs to s + At, preserving every mismatch.

Muller et al., §2.3 Proposition 1, gives contextuality degree three. Li, Gupta and Ganesh, §4 Lemmas 6–8 and Proposition 10, give the Pauli grid identity, the incidences and the necessary ruling shape for doilies of quadrics. Their §6 Theorem 15 counts optimizers of the four-qubit hyperbolic quadric. The theorem here classifies all attainable patterns and their fibers in one labeled doily. The checked matrix identification uses the standard two-qubit model. The binary classification applies to any sign vector satisfying the ten odd grid checks.

## References

- Truth anchor: `D5/S3/Quantum/Contextuality/DoilyOptimalAssignments.result`
- Dependency: [D5/S3/Quantum/Contextuality/LinearDoilyNegativeLineParity](LinearDoilyNegativeLineParity.md)
