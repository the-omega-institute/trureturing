# Four-run threshold eccentricity integrality

## Abstract

The maximum-endpoint eccentricity spectrum of four-run threshold graphs has a complete cubic test.

**Definition 1.1 (Run sizes).**

$$\forall a \in \mathbb{N},\; \forall b \in \mathbb{N},\; \forall c \in \mathbb{N},\; \forall t \in \mathbb{N},\; \operatorname{sizes}\left(a, b, c, t\right) = [a,b,c,t]$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/MannaMandalTuraThresholdIntegrality.sizes` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Pallabi Manna; Santanu Mandal; Fernando C. Tura (2026). *The Spectral Theory of Threshold Graphs: A Survey*. URL: <https://arxiv.org/pdf/2610.22838v1>.

*Commentary.*

The zero-based labels are the runs S₁, T₁, S₂, T₂ in chronological order.

**Definition 1.2 (Run coordinates).**

$$\forall a \in \mathbb{N},\; \forall b \in \mathbb{N},\; \forall c \in \mathbb{N},\; \forall t \in \mathbb{N},\; \operatorname{Vertex}\left(a, b, c, t\right) = \Sigma i: \operatorname{Fin}\left(4\right), \operatorname{Fin}\left(\operatorname{sizes}\left(a, b, c, t\right)\left(i\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/MannaMandalTuraThresholdIntegrality.Vertex` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Pallabi Manna; Santanu Mandal; Fernando C. Tura (2026). *The Spectral Theory of Threshold Graphs: A Survey*. URL: <https://arxiv.org/pdf/2610.22838v1>.

*Commentary.*

Each run contains precisely its specified number of vertices.

**Definition 1.3 (Threshold creation graph).**

$$\forall a \in \mathbb{N},\; \forall b \in \mathbb{N},\; \forall c \in \mathbb{N},\; \forall t \in \mathbb{N},\; \forall u \in \operatorname{Vertex}\left(a, b, c, t\right),\; \forall v \in \operatorname{Vertex}\left(a, b, c, t\right),\; (\operatorname{Adj}\left(\operatorname{graph}\left(a, b, c, t\right), u, v\right)) \Leftrightarrow ((u \neq v) \land ((\operatorname{max}\left(\operatorname{fst}\left(u\right), \operatorname{fst}\left(v\right)\right) = 1) \lor (\operatorname{max}\left(\operatorname{fst}\left(u\right), \operatorname{fst}\left(v\right)\right) = 3)))$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/MannaMandalTuraThresholdIntegrality.graph` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Pallabi Manna; Santanu Mandal; Fernando C. Tura (2026). *The Spectral Theory of Threshold Graphs: A Survey*. URL: <https://arxiv.org/pdf/2610.22838v1>.

*Commentary.*

Distinct vertices are adjacent exactly when the later run is dominating. Within a dominating run all distinct vertices are adjacent. This realizes the creation pattern 0ᵃ1ᵇ0ᶜ1ᵗ.

**Definition 1.4 (Monic half-eigenvalue polynomial).**

$$\forall a \in \mathbb{N},\; \forall b \in \mathbb{N},\; \forall c \in \mathbb{N},\; \operatorname{cubic}\left(a, b, c\right) = X^{3} + \operatorname{C}\left(2 - ((a: \mathbb{Z}) + (c: \mathbb{Z}))\right) \cdot X^{2} + \operatorname{C}\left(((a: \mathbb{Z}) - 1) \cdot ((c: \mathbb{Z}) - 1) - (c: \mathbb{Z}) \cdot (a: \mathbb{Z}) - (c: \mathbb{Z}) \cdot (b: \mathbb{Z})\right) \cdot X + \operatorname{C}\left((b: \mathbb{Z}) \cdot (c: \mathbb{Z}) \cdot ((a: \mathbb{Z}) - 1)\right)$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/MannaMandalTuraThresholdIntegrality.cubic` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Pallabi Manna; Santanu Mandal; Fernando C. Tura (2026). *The Spectral Theory of Threshold Graphs: A Survey*. URL: <https://arxiv.org/pdf/2610.22838v1>.

*Commentary.*

This integer polynomial is p(y)=y(y−(a−1))(y−(c−1))−cay−cb(y−(a−1)).

**Definition 1.5 (Characteristic cubic on the three earlier runs).**

$$\forall a \in \mathbb{N},\; \forall b \in \mathbb{N},\; \forall c \in \mathbb{N},\; \operatorname{scaledCubic}\left(a, b, c\right) = X \cdot (X - \operatorname{C}\left(2 \cdot ((a: \mathbb{R}) - 1)\right)) \cdot (X - \operatorname{C}\left(2 \cdot ((c: \mathbb{R}) - 1)\right)) - \operatorname{C}\left(4 \cdot (c: \mathbb{R}) \cdot (a: \mathbb{R})\right) \cdot X - \operatorname{C}\left(4 \cdot (c: \mathbb{R}) \cdot (b: \mathbb{R})\right) \cdot (X - \operatorname{C}\left(2 \cdot ((a: \mathbb{R}) - 1)\right))$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/MannaMandalTuraThresholdIntegrality.scaledCubic` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Pallabi Manna; Santanu Mandal; Fernando C. Tura (2026). *The Spectral Theory of Threshold Graphs: A Survey*. URL: <https://arxiv.org/pdf/2610.22838v1>.

*Commentary.*

At a complex scalar λ this polynomial evaluates to 8p(λ/2).

**Theorem 1.6 (Full characteristic polynomial).**

$$\forall a \in \mathbb{N},\; \forall b \in \mathbb{N},\; \forall c \in \mathbb{N},\; \forall t \in \mathbb{N},\; ((0 < a) \land ((0 < b) \land ((0 < c) \land (0 < t)))) \Rightarrow ((\operatorname{Connected}\left(\operatorname{graph}\left(a, b, c, t\right)\right)) \land ((\operatorname{charpoly}\left(\begin{pmatrix}(a: \mathbb{Z}) - 1&0&(c: \mathbb{Z})\\0&0&(c: \mathbb{Z})\\(a: \mathbb{Z})&(b: \mathbb{Z})&(c: \mathbb{Z}) - 1\end{pmatrix}\right) = \operatorname{cubic}\left(a, b, c\right)) \land (\operatorname{charpoly}\left(\operatorname{eccentricityMatrix}\left(\operatorname{false}, \operatorname{graph}\left(a, b, c, t\right)\right)\right) = \operatorname{scaledCubic}\left(a, b, c\right) \cdot (X - \operatorname{C}\left((t: \mathbb{R}) - 1\right)) \cdot (X + \operatorname{C}\left(2\right))^{a - 1} \cdot X^{b - 1} \cdot (X + \operatorname{C}\left(2\right))^{c - 1} \cdot (X + \operatorname{C}\left(1\right))^{t - 1})))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/MannaMandalTuraThresholdIntegrality.spectrum_factor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Pallabi Manna; Santanu Mandal; Fernando C. Tura (2026). *The Spectral Theory of Threshold Graphs: A Survey*. URL: <https://arxiv.org/pdf/2610.22838v1>.

*Commentary.*

Theorem 13.5 and Conjecture 13.6 are in Section 13.2 on PDF page 17 of arXiv:2610.22838v1. Use the maximum-endpoint eccentricity matrix eccentricityMatrix(false,G). The final run is universal and has eccentricity one. Every earlier vertex has a nonneighbor in S₂ or S₁ even when one of those runs is a singleton. Its distance to that nonneighbor is two via the final clique. The final clique has zero cross entries with the earlier runs.

Positivity of each run gives four nonempty maximal creation runs. Dropping any one positivity condition admits a zero run. For run sizes n₁=a, n₂=b, n₃=c, n₄=t, the displayed product has degree 4+Σᵢ max(nᵢ−1,0) because natural subtraction truncates the exponents. The graph polynomial has degree Σᵢ nᵢ, so the displayed degree exceeds it by the number of empty runs. The splitting and integrality criteria here are stated on the positive four-run domain.

For each run separate a representative coordinate from the other coordinates. The change of basis has determinant one, with incidence of the run representatives in the lower left block. Conjugating gives an upper triangular block matrix with the run-constant quotient and a local diagonal. The former is twice the displayed three-by-three matrix together with the final scalar t−1. The latter has entries −2, 0, −2, −1 with multiplicities a−1, b−1, c−1, t−1. Expanding the quotient determinant gives the characteristic polynomial above.

**Definition 1.7 (Integral eccentricity spectrum).**

$$\forall a \in \mathbb{N},\; \forall b \in \mathbb{N},\; \forall c \in \mathbb{N},\; \forall t \in \mathbb{N},\; (\operatorname{integral}\left(a, b, c, t\right)) \Leftrightarrow (\forall lambda \in \mathbb{C},\; (\operatorname{aeval}\left(lambda, \operatorname{charpoly}\left(\operatorname{eccentricityMatrix}\left(\operatorname{false}, \operatorname{graph}\left(a, b, c, t\right)\right)\right)\right) = 0) \Rightarrow (\exists z \in \mathbb{Z},\; lambda = (z: \mathbb{C})))$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/MannaMandalTuraThresholdIntegrality.integral` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Pallabi Manna; Santanu Mandal; Fernando C. Tura (2026). *The Spectral Theory of Threshold Graphs: A Survey*. URL: <https://arxiv.org/pdf/2610.22838v1>.

*Commentary.*

Every complex characteristic root of the real eccentricity matrix is the image of an integer. Its entries are symmetric, so this is the usual spectral integrality condition.

**Theorem 1.8 (Exact integer splitting criterion).**

$$\forall a \in \mathbb{N},\; \forall b \in \mathbb{N},\; \forall c \in \mathbb{N},\; \forall t \in \mathbb{N},\; ((0 < a) \land ((0 < b) \land ((0 < c) \land (0 < t)))) \Rightarrow ((\operatorname{integral}\left(a, b, c, t\right)) \Leftrightarrow (\exists r \in \mathbb{Z},\; \exists s \in \mathbb{Z},\; \exists z \in \mathbb{Z},\; \operatorname{cubic}\left(a, b, c\right) = (X - \operatorname{C}\left(r\right)) \cdot (X - \operatorname{C}\left(s\right)) \cdot (X - \operatorname{C}\left(z\right))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/MannaMandalTuraThresholdIntegrality.integral_iff_cubic` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Pallabi Manna; Santanu Mandal; Fernando C. Tura (2026). *The Spectral Theory of Threshold Graphs: A Survey*. URL: <https://arxiv.org/pdf/2610.22838v1>.

*Commentary.*

All the local factors are integral. The three remaining eigenvalues are twice the roots of p. If twice a root is integral, the root is rational and is integral over the integers because p is monic. The integral root theorem makes the root an integer. The cubic splits over the complex numbers, and hence its three roots counted with multiplicity are integers precisely under the stated factorization.

**Theorem 1.9 (Integer coefficient equations).**

$$\forall a \in \mathbb{N},\; \forall b \in \mathbb{N},\; \forall c \in \mathbb{N},\; \forall t \in \mathbb{N},\; ((0 < a) \land ((0 < b) \land ((0 < c) \land (0 < t)))) \Rightarrow ((\operatorname{integral}\left(a, b, c, t\right)) \Leftrightarrow (\exists r \in \mathbb{Z},\; \exists s \in \mathbb{Z},\; \exists z \in \mathbb{Z},\; (r + s + z = (a: \mathbb{Z}) + (c: \mathbb{Z}) - 2) \land ((r \cdot s + r \cdot z + s \cdot z = ((a: \mathbb{Z}) - 1) \cdot ((c: \mathbb{Z}) - 1) - (c: \mathbb{Z}) \cdot (a: \mathbb{Z}) - (c: \mathbb{Z}) \cdot (b: \mathbb{Z})) \land (r \cdot s \cdot z = -((b: \mathbb{Z}) \cdot (c: \mathbb{Z}) \cdot ((a: \mathbb{Z}) - 1))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/MannaMandalTuraThresholdIntegrality.integral_iff_diophantine` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Pallabi Manna; Santanu Mandal; Fernando C. Tura (2026). *The Spectral Theory of Threshold Graphs: A Survey*. URL: <https://arxiv.org/pdf/2610.22838v1>.

*Commentary.*

Equating the coefficients of the three linear factors yields the three Viète equations. If a≥2 the nonzero integer roots are signed divisors of bc(a−1). Enumerating these divisors and testing the equations is a finite complete test for arbitrary positive b,c,t.

**Theorem 1.10 (Singleton first run).**

$$\forall b \in \mathbb{N},\; \forall c \in \mathbb{N},\; \forall t \in \mathbb{N},\; ((0 < b) \land ((0 < c) \land (0 < t))) \Rightarrow ((\operatorname{integral}\left(1, b, c, t\right)) \Leftrightarrow (\exists q \in \mathbb{Z},\; q^{2} = ((c: \mathbb{Z}) - 1)^{2} + 4 \cdot (c: \mathbb{Z}) \cdot (1 + (b: \mathbb{Z}))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/MannaMandalTuraThresholdIntegrality.integral_iff_singleton` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Pallabi Manna; Santanu Mandal; Fernando C. Tura (2026). *The Spectral Theory of Threshold Graphs: A Survey*. URL: <https://arxiv.org/pdf/2610.22838v1>.

*Commentary.*

At a=1 the cubic has a zero root. The remaining roots have sum c−1 and product −c(1+b). They are integers exactly when the quadratic discriminant is a square. Its square root has the same parity as c−1, as follows by reducing both squares modulo four.

**Definition 1.11 (Printed example).**

$$(\operatorname{printedTripleClaim}) \Leftrightarrow (\exists t \in \mathbb{N},\; (0 < t) \land (\operatorname{integral}\left(7, 5, 6, t\right)))$$

*Formalization.* `D5/S3/Combinatorics/SpectralGraph/MannaMandalTuraThresholdIntegrality.printedTripleClaim` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Pallabi Manna; Santanu Mandal; Fernando C. Tura (2026). *The Spectral Theory of Threshold Graphs: A Survey*. URL: <https://arxiv.org/pdf/2610.22838v1>.

*Commentary.*

Conjecture 13.6 asserts that the printed triple is integral for every positive final run. This proposition isolates the implied existence of one such final run.

**Theorem 1.12 (The printed triple fails).**

$$\neg \operatorname{printedTripleClaim}$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/MannaMandalTuraThresholdIntegrality.not_printedTripleClaim` (`✓ std3`). ∎

*Resolves.* `Problems/manna-mandal-tura-2026-threshold-eccentricity-integrality` (refuted) by `D5/S3/Combinatorics/SpectralGraph/MannaMandalTuraThresholdIntegrality.not_printedTripleClaim`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"manna-mandal-tura-2026-threshold-eccentricity-integrality","declaration_gid":"D5/S3/Combinatorics/SpectralGraph/MannaMandalTuraThresholdIntegrality.not_printedTripleClaim","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Pallabi Manna; Santanu Mandal; Fernando C. Tura (2026). *The Spectral Theory of Threshold Graphs: A Survey*. URL: <https://arxiv.org/pdf/2610.22838v1>.

*Commentary.*

For (7,5,6) the half-eigenvalue polynomial is y³−11y²−42y+180. Its reduction modulo eleven is y³+2y+4. Testing all eleven residue classes gives no zero, so the polynomial has no integer root. Every positive final clique therefore gives a nonintegral eccentricity spectrum.

**Theorem 1.13 (An unbounded family of integral graphs).**

$$\forall k \in \mathbb{N},\; (1 \leq k) \Rightarrow ((0 < 2 \cdot k^{2} - 1) \land ((0 < k^{2} \cdot (4 \cdot k^{2} - 1)) \land ((k \leq 2 \cdot k^{2} - 1) \land ((\operatorname{cubic}\left(2 \cdot k^{2} - 1, k^{2} \cdot (4 \cdot k^{2} - 1), 1\right) = (X - \operatorname{C}\left(-((2 \cdot k^{2} - 1: \mathbb{Z})) - 1\right)) \cdot (X - \operatorname{C}\left((2 \cdot k^{2} - 1: \mathbb{Z}) - (k: \mathbb{Z})\right)) \cdot (X - \operatorname{C}\left((2 \cdot k^{2} - 1: \mathbb{Z}) + (k: \mathbb{Z})\right))) \land (\forall t \in \mathbb{N},\; (0 < t) \Rightarrow (\operatorname{integral}\left(2 \cdot k^{2} - 1, k^{2} \cdot (4 \cdot k^{2} - 1), 1, t\right)))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/SpectralGraph/MannaMandalTuraThresholdIntegrality.infinite_family` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Pallabi Manna; Santanu Mandal; Fernando C. Tura (2026). *The Spectral Theory of Threshold Graphs: A Survey*. URL: <https://arxiv.org/pdf/2610.22838v1>.

*Commentary.*

For k≥1 set a=2k²−1, b=k²(4k²−1), c=1. The displayed cubic identity gives the three integer roots −a−1, a−k, a+k with multiplicity. At k=1 these are −2, 0, 2 for the triple (1,3,1). At k=0 both a and b are zero in natural arithmetic, so the positivity threshold is sharp. The first run is at least k, so infinitely many positive triples work for every positive final run.

## References

- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/MannaMandalTuraThresholdIntegrality.Vertex`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/MannaMandalTuraThresholdIntegrality.cubic`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/MannaMandalTuraThresholdIntegrality.graph`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/MannaMandalTuraThresholdIntegrality.infinite_family`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/MannaMandalTuraThresholdIntegrality.integral`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/MannaMandalTuraThresholdIntegrality.integral_iff_cubic`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/MannaMandalTuraThresholdIntegrality.integral_iff_diophantine`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/MannaMandalTuraThresholdIntegrality.integral_iff_singleton`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/MannaMandalTuraThresholdIntegrality.not_printedTripleClaim`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/MannaMandalTuraThresholdIntegrality.printedTripleClaim`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/MannaMandalTuraThresholdIntegrality.scaledCubic`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/MannaMandalTuraThresholdIntegrality.sizes`
- Truth anchor: `D5/S3/Combinatorics/SpectralGraph/MannaMandalTuraThresholdIntegrality.spectrum_factor`
- Dependency: [D5/S3/Combinatorics/SpectralGraph/Cographs/MannaMandalTuraEccentricityDensity](Cographs/MannaMandalTuraEccentricityDensity.md)
