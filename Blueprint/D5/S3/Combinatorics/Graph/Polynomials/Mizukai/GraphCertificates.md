# Graph certificates for the two Negami witnesses

## Abstract

Edge subsets, spanning rank and triangle products for the two Negami witnesses.

**Definition 1.1 (The actual-edge state sum).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/Mizukai/GraphCertificates.graphNegami`

*Formalization.* `D5/S3/Combinatorics/Graph/Polynomials/Mizukai/GraphCertificates.graphNegami` (`✓ std3`).

*Citation.* Iwao Mizukai (2026). *The Negami Polynomial and Broken-Circuit Stanley–Reisner Rings*. DOI: [10.48550/arXiv.2609.05936](https://doi.org/10.48550/arXiv.2609.05936). URL: <https://arxiv.org/abs/2609.05936v2>.

*Commentary.*

Each state is a subset of the graph's edge set on the original seven vertices. Its monomial uses exponents given by the number of spanning components, the subset size and the size of its edge complement.

**Definition 1.2 (Spanning ranks and triangle products).**

Lean statement: `D5/S3/Combinatorics/Graph/Polynomials/Mizukai/GraphCertificates.TriangleCertificate`

*Formalization.* `D5/S3/Combinatorics/Graph/Polynomials/Mizukai/GraphCertificates.TriangleCertificate` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Iwao Mizukai (2026). *The Negami Polynomial and Broken-Circuit Stanley–Reisner Rings*. DOI: [10.48550/arXiv.2609.05936](https://doi.org/10.48550/arXiv.2609.05936). URL: <https://arxiv.org/abs/2609.05936v2>.

*Commentary.*

Merging the endpoint blocks of selected edges gives precisely the connected-component partition. The rank is seven minus the block count. The certificate characterizes rank-two subsets of size three, checks rank addition when an outside edge is adjoined, and proves injectivity of the resulting four-edge union among these products.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/Mizukai/GraphCertificates.TriangleCertificate`
- Truth anchor: `D5/S3/Combinatorics/Graph/Polynomials/Mizukai/GraphCertificates.graphNegami`
