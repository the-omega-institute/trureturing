# Conjecture 2 for unidirectional migration

## Abstract

An exact growth lower bound refutes Conjecture 2 for the three-season system.

**Definition 1.1 (First seasonal generator).**

$$\forall a \in \mathbb{R},\; \forall b \in \mathbb{R},\; \forall m \in \mathbb{R},\; \operatorname{seasonOne}\left(a, b, m\right) = [[a - m,0,0],[m,b,0],[0,0,b]]$$

*Formalization.* `D5/S3/LinearAlgebra/Matrix/BlssThreeSeasonRefutation.seasonOne` (`✓ std3`).

*Citation.* Michel Benaïm and Claude Lobry and Tewfik Sari and Edouard Strickler (2025). *Dispersal-induced growth or decay in a time-periodic environment. The case of reducible migration matrices*. DOI: [10.48550/arXiv.2407.07553](https://doi.org/10.48550/arXiv.2407.07553).

*Commentary.*

Equation (40) gives this generator for the first third of the period.

**Definition 1.2 (Second seasonal generator).**

$$\forall a \in \mathbb{R},\; \forall b \in \mathbb{R},\; \forall m \in \mathbb{R},\; \operatorname{seasonTwo}\left(a, b, m\right) = [[b,0,m],[0,b,0],[0,0,a - m]]$$

*Formalization.* `D5/S3/LinearAlgebra/Matrix/BlssThreeSeasonRefutation.seasonTwo` (`✓ std3`).

*Citation.* Michel Benaïm and Claude Lobry and Tewfik Sari and Edouard Strickler (2025). *Dispersal-induced growth or decay in a time-periodic environment. The case of reducible migration matrices*. DOI: [10.48550/arXiv.2407.07553](https://doi.org/10.48550/arXiv.2407.07553).

*Commentary.*

Equation (40) gives this generator for the middle third of the period.

**Definition 1.3 (Third seasonal generator).**

$$\forall a \in \mathbb{R},\; \forall b \in \mathbb{R},\; \forall m \in \mathbb{R},\; \operatorname{seasonThree}\left(a, b, m\right) = [[b,0,0],[0,a - m,0],[0,m,b]]$$

*Formalization.* `D5/S3/LinearAlgebra/Matrix/BlssThreeSeasonRefutation.seasonThree` (`✓ std3`).

*Citation.* Michel Benaïm and Claude Lobry and Tewfik Sari and Edouard Strickler (2025). *Dispersal-induced growth or decay in a time-periodic environment. The case of reducible migration matrices*. DOI: [10.48550/arXiv.2407.07553](https://doi.org/10.48550/arXiv.2407.07553).

*Commentary.*

Equation (40) gives this generator for the last third of the period.

**Definition 1.4 (Monodromy of system (39)).**

$$\forall a \in \mathbb{R},\; \forall b \in \mathbb{R},\; \forall m \in \mathbb{R},\; \forall T \in \mathbb{R},\; \operatorname{monodromy}\left(a, b, m, T\right) = \operatorname{exp}\left(\frac{T}{3} \cdot \operatorname{seasonThree}\left(a, b, m\right)\right) \cdot \operatorname{exp}\left(\frac{T}{3} \cdot \operatorname{seasonTwo}\left(a, b, m\right)\right) \cdot \operatorname{exp}\left(\frac{T}{3} \cdot \operatorname{seasonOne}\left(a, b, m\right)\right)$$

*Formalization.* `D5/S3/LinearAlgebra/Matrix/BlssThreeSeasonRefutation.monodromy` (`✓ std3`).

*Citation.* Michel Benaïm and Claude Lobry and Tewfik Sari and Edouard Strickler (2025). *Dispersal-induced growth or decay in a time-periodic environment. The case of reducible migration matrices*. DOI: [10.48550/arXiv.2407.07553](https://doi.org/10.48550/arXiv.2407.07553).

*Commentary.*

Each season lasts T/3. The state is a column vector, so the first season acts through the rightmost factor.

**Definition 1.5 (Growth rate per unit time).**

$$\forall a \in \mathbb{R},\; \forall b \in \mathbb{R},\; \forall m \in \mathbb{R},\; \forall T \in \mathbb{R},\; \operatorname{growth}\left(a, b, m, T\right) = \frac{\operatorname{log}\left(\operatorname{toReal}\left(\operatorname{spectralRadius}\left(\mathbb{C}, \operatorname{map}\left(\operatorname{monodromy}\left(a, b, m, T\right), \operatorname{algebraMap}\left(\mathbb{R}, \mathbb{C}\right)\right)\right)\right)\right)}{T}$$

*Formalization.* `D5/S3/LinearAlgebra/Matrix/BlssThreeSeasonRefutation.growth` (`✓ std3`).

*Citation.* Michel Benaïm and Claude Lobry and Tewfik Sari and Edouard Strickler (2025). *Dispersal-induced growth or decay in a time-periodic environment. The case of reducible migration matrices*. DOI: [10.48550/arXiv.2407.07553](https://doi.org/10.48550/arXiv.2407.07553).

*Commentary.*

The positive Perron root of the monodromy is the spectral radius after complexifying the matrix entrywise. Taking its real value, logarithm and quotient by T gives the growth rate per unit of physical time.

**Definition 1.6 (Conjecture 2).**

$$\operatorname{claim} \Leftrightarrow \left(\forall a \in \mathbb{R},\; \forall b \in \mathbb{R},\; b \le a \Rightarrow \left(\left(\forall T \in \mathbb{R},\; 0 < T \Rightarrow \operatorname{Tendsto}\left(m \mapsto \operatorname{growth}\left(a, b, m, T\right), \operatorname{atTop}, \operatorname{nhds}\left(b\right)\right)\right) \land \left(\forall m \in \mathbb{R},\; 0 < m \Rightarrow \operatorname{Tendsto}\left(T \mapsto \operatorname{growth}\left(a, b, m, T\right), \operatorname{atTop}, \operatorname{nhds}\left(\frac{a + b - m}{2}\right)\right)\right)\right)\right)$$

*Formalization.* `D5/S3/LinearAlgebra/Matrix/BlssThreeSeasonRefutation.claim` (`✓ std3`).

*Citation.* Michel Benaïm and Claude Lobry and Tewfik Sari and Edouard Strickler (2025). *Dispersal-induced growth or decay in a time-periodic environment. The case of reducible migration matrices*. DOI: [10.48550/arXiv.2407.07553](https://doi.org/10.48550/arXiv.2407.07553).

*Commentary.*

For all real growth rates with b ≤ a, the large-migration limit at each positive period is claimed to be b. The long-period limit at each positive migration rate is claimed to be (a + b − m)/2. Both real atTop filters are eventually in the positive half-line.

**Theorem 1.7 (Strict refutation).**

$$\neg \operatorname{claim}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/BlssThreeSeasonRefutation.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Michel Benaïm and Claude Lobry and Tewfik Sari and Edouard Strickler (2025). *Dispersal-induced growth or decay in a time-periodic environment. The case of reducible migration matrices*. DOI: [10.48550/arXiv.2407.07553](https://doi.org/10.48550/arXiv.2407.07553).

*Commentary.*

Take a = 1, b = −1 and m = 3. These rates also satisfy a > 0 > b and a + 2b < 0. With u = exp(−T/3) and v = 3(1 − u), the normalized monodromy has rows (u, 0, v), (uv, u, 0) and (v², v, u). Each column sum is at least one, and the square of the matrix has positive entries. The original monodromy is exp(−T) times this matrix. Summing the positive Perron eigenvector equation bounds the spectral radius below by exp(−T). The growth rate is at least −1 for every T > 0, which excludes convergence to the claimed value −3/2.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/BlssThreeSeasonRefutation.claim`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/BlssThreeSeasonRefutation.growth`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/BlssThreeSeasonRefutation.monodromy`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/BlssThreeSeasonRefutation.result`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/BlssThreeSeasonRefutation.seasonOne`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/BlssThreeSeasonRefutation.seasonThree`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/BlssThreeSeasonRefutation.seasonTwo`
- Dependency: [D5/S3/Combinatorics/Graph/PerronFrobenius/MCMCSupplier/LinearAlgebra/Matrix/PerronFrobenius/Dominance](../../Combinatorics/Graph/PerronFrobenius/MCMCSupplier/LinearAlgebra/Matrix/PerronFrobenius/Dominance.md)
