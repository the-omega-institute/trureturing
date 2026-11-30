# Conjecture 2 for unidirectional migration

## Abstract

Exact growth limits for the unidirectional three-season system.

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

**Theorem 1.7 (Exact high-migration and long-period limits).**

$$\forall a \in \mathbb{R},\; \forall b \in \mathbb{R},\; b \le a \Rightarrow \left(\left(\forall T \in \mathbb{R},\; 0 < T \Rightarrow \operatorname{Tendsto}\left(m \mapsto \operatorname{growth}\left(a, b, m, T\right), \operatorname{atTop}, \operatorname{nhds}\left(b\right)\right)\right) \land \left(\forall m \in \mathbb{R},\; 0 < m \Rightarrow \operatorname{Tendsto}\left(T \mapsto \operatorname{growth}\left(a, b, m, T\right), \operatorname{atTop}, \operatorname{nhds}\left(\operatorname{max}\left(b, \frac{a + b - m}{2}\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/BlssThreeSeasonRefutation.correctedLimits` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Michel Benaïm and Claude Lobry and Tewfik Sari and Edouard Strickler (2025). *Dispersal-induced growth or decay in a time-periodic environment. The case of reducible migration matrices*. DOI: [10.48550/arXiv.2407.07553](https://doi.org/10.48550/arXiv.2407.07553).

*Commentary.*

Write h = T/3 and d = a − b − m. After removing exp(bT), the monodromy is the cube of the nonnegative matrix with rows (0, 0, 1), (u, 0, 0), and (v, 1, 0). Here u = exp(dh), with v = mh at d = 0 and v = (m/d)(u − 1) otherwise. Its positive Perron root y satisfies y³ = vy + u and v ≤ y² ≤ v + u, with y ≥ 1. The growth is b + log(y²)/(2h). For d > 0, both bounds on y² grow like exp(dh). At d = 0 their logarithms grow sublinearly, and for d < 0 the upper bound stays bounded. For fixed h > 0 at high migration, u tends to zero and v tends to one.

**Theorem 1.8 (Strict refutation).**

$$\neg (\forall a \in \mathbb{R},\; \forall b \in \mathbb{R},\; b \le a \Rightarrow \left(\left(\forall T \in \mathbb{R},\; 0 < T \Rightarrow \operatorname{Tendsto}\left(m \mapsto \operatorname{growth}\left(a, b, m, T\right), \operatorname{atTop}, \operatorname{nhds}\left(b\right)\right)\right) \land \left(\forall m \in \mathbb{R},\; 0 < m \Rightarrow \operatorname{Tendsto}\left(T \mapsto \operatorname{growth}\left(a, b, m, T\right), \operatorname{atTop}, \operatorname{nhds}\left(\frac{a + b - m}{2}\right)\right)\right)\right))$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/BlssThreeSeasonRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/benaim-lobry-sari-strickler-2025-conjecture-2` (refuted) by `D5/S3/LinearAlgebra/Matrix/BlssThreeSeasonRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"benaim-lobry-sari-strickler-2025-conjecture-2","declaration_gid":"D5/S3/LinearAlgebra/Matrix/BlssThreeSeasonRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Michel Benaïm and Claude Lobry and Tewfik Sari and Edouard Strickler (2025). *Dispersal-induced growth or decay in a time-periodic environment. The case of reducible migration matrices*. DOI: [10.48550/arXiv.2407.07553](https://doi.org/10.48550/arXiv.2407.07553).

*Commentary.*

Take a = 1, b = −1 and m = 3. These rates satisfy a > 0 > b and a + 2b < 0. The exact long-period limit is −1 at these parameters, whereas Conjecture 2 predicts −3/2. Theorem 15 of the source already gives a lower bound of −1 for all positive periods, which is sufficient to exclude the conjectured limit.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/BlssThreeSeasonRefutation.claim`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/BlssThreeSeasonRefutation.correctedLimits`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/BlssThreeSeasonRefutation.growth`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/BlssThreeSeasonRefutation.monodromy`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/BlssThreeSeasonRefutation.result`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/BlssThreeSeasonRefutation.seasonOne`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/BlssThreeSeasonRefutation.seasonThree`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/BlssThreeSeasonRefutation.seasonTwo`
- Dependency: [D5/S3/Combinatorics/Graph/PerronFrobenius/MCMCSupplier/LinearAlgebra/Matrix/PerronFrobenius/Dominance](../../Combinatorics/Graph/PerronFrobenius/MCMCSupplier/LinearAlgebra/Matrix/PerronFrobenius/Dominance.md)
