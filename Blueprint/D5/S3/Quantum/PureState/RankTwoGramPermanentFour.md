# Least permanent of a rank-two complex correlation matrix of order four

## Abstract

The Gram matrix of four unit vectors in a two-dimensional complex space has permanent at least 8/3, with equality exactly when the Bloch vectors form a regular tetrahedron.

**Definition 1.1 (Bloch vector).**

$$\forall u \in \mathbb{C}^{2}, \operatorname{b}\left(u\right)=(2 \operatorname{Re}\left(\overline{u_{0}} u_{1}\right), 2 \operatorname{Im}\left(\overline{u_{0}} u_{1}\right), \left|u_{0}\right|^{2}-\left|u_{1}\right|^{2})$$

*Formalization.* `D5/S3/Quantum/PureState/RankTwoGramPermanentFour.bloch` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For u in the two-dimensional complex Euclidean space, b(u) is the real vector of the expectation values of the three Pauli matrices. The definition does not assume that u is a unit vector; for unit vectors b(u) has length one.

**Theorem 1.2 (Three unit vectors).**

$$\forall u: \operatorname{Fin}\left(3\right) \to \mathbb{C}^{2}, (\forall i, \left\lVert u_{i} \right\rVert=1) \Rightarrow \frac{\operatorname{per}\left(\operatorname{G}\left(u\right)\right)}{6}=\frac{1}{4}+\frac{\left\lVert \sum_{i} \operatorname{b}\left(u_{i}\right) \right\rVert^{2}}{12}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/PureState/RankTwoGramPermanentFour.permanent_gram_three` (`✓ std3`). ∎

*Citation.* Haakan Hedenmalm and Song-Yan Xie (2026). *Exponential Green energies, quantization, and minimizers on compact Riemann surfaces*. DOI: [10.48550/arXiv.2610.15004](https://doi.org/10.48550/arXiv.2610.15004). URL: <https://arxiv.org/abs/2610.15004v2>.

*Commentary.*

Here G(u) is the Gram matrix with entries the inner products of u i and u j. For three unit vectors the permanent is determined by the length of the sum of the Bloch vectors, so its least value 3/2 occurs exactly when they sum to zero. The permanent is the sum of 1, the three squared overlaps, and the two oriented triangle products. Writing the rank-one projector of a unit vector through its Bloch vector, each squared overlap is (1 + x)/2 with x the inner product of the two Bloch vectors, and the two triangle products add up to (1 + x + y + z)/2, with x, y and z the three inner products. The minimum for three vectors is a theorem of Hedenmalm and Xie.

**Theorem 1.3 (Four unit vectors).**

$$\begin{aligned}\forall u: \operatorname{Fin}\left(4\right) \to \mathbb{C}^{2}, (\forall i, \left\lVert u_{i} \right\rVert=1) \Rightarrow\\\frac{\operatorname{per}\left(\operatorname{G}\left(u\right)\right)}{24}=\frac{5}{16}(1\\+\frac{1}{3}(\langle \operatorname{b}\left(u_{0}\right), \operatorname{b}\left(u_{1}\right) \rangle_{\mathbb{R}}+\langle \operatorname{b}\left(u_{0}\right), \operatorname{b}\left(u_{2}\right) \rangle_{\mathbb{R}}+\langle \operatorname{b}\left(u_{0}\right), \operatorname{b}\left(u_{3}\right) \rangle_{\mathbb{R}}+\langle \operatorname{b}\left(u_{1}\right), \operatorname{b}\left(u_{2}\right) \rangle_{\mathbb{R}}+\langle \operatorname{b}\left(u_{1}\right), \operatorname{b}\left(u_{3}\right) \rangle_{\mathbb{R}}+\langle \operatorname{b}\left(u_{2}\right), \operatorname{b}\left(u_{3}\right) \rangle_{\mathbb{R}})\\+\frac{1}{15}(\langle \operatorname{b}\left(u_{0}\right), \operatorname{b}\left(u_{1}\right) \rangle_{\mathbb{R}}\langle \operatorname{b}\left(u_{2}\right), \operatorname{b}\left(u_{3}\right) \rangle_{\mathbb{R}}+\langle \operatorname{b}\left(u_{0}\right), \operatorname{b}\left(u_{2}\right) \rangle_{\mathbb{R}}\langle \operatorname{b}\left(u_{1}\right), \operatorname{b}\left(u_{3}\right) \rangle_{\mathbb{R}}+\langle \operatorname{b}\left(u_{0}\right), \operatorname{b}\left(u_{3}\right) \rangle_{\mathbb{R}}\langle \operatorname{b}\left(u_{1}\right), \operatorname{b}\left(u_{2}\right) \rangle_{\mathbb{R}}))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/PureState/RankTwoGramPermanentFour.permanent_gram_four` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Haakan Hedenmalm and Song-Yan Xie (2026). *Exponential Green energies, quantization, and minimizers on compact Riemann surfaces*. DOI: [10.48550/arXiv.2610.15004](https://doi.org/10.48550/arXiv.2610.15004). URL: <https://arxiv.org/abs/2610.15004v2>.

*Commentary.*

The permanent of the Gram matrix of four unit vectors is a polynomial in the inner products of the Bloch vectors: a multiple of 1 + S/3 + T/15, where S is the sum over the six pairs and T the sum over the three perfect matchings of the products of the two inner products. In particular the permanent is real. Sort the twenty-four permutations by cycle type. Transpositions and double transpositions give squared overlaps and their products. A three-cycle and its inverse give half of one plus the three inner products. A four-cycle through i, j, k, l and its inverse give a quarter of 1 + S + (ij)(kl) - (ik)(jl) + (il)(jk), where (ij) is the inner product of the Bloch vectors of u i and u j. The three pairs of inverse four-cycles together contribute (3 + 3S + T)/4, and adding all types gives the formula.

**Theorem 1.4 (Lower bound and equality case).**

$$\begin{aligned}\forall u: \operatorname{Fin}\left(4\right) \to \mathbb{C}^{2}, (\forall i, \left\lVert u_{i} \right\rVert=1) \Rightarrow\\\operatorname{Im}\left(\operatorname{per}\left(\operatorname{G}\left(u\right)\right)\right)=0 \land \frac{8}{3} \le \operatorname{Re}\left(\operatorname{per}\left(\operatorname{G}\left(u\right)\right)\right) \land\\\frac{1}{9}+\frac{\left\lVert \sum_{i} \operatorname{b}\left(u_{i}\right) \right\rVert^{2}}{36}+\frac{(\left\lVert \sum_{i} \operatorname{b}\left(u_{i}\right) \right\rVert^{2})^{2}}{576} \le \frac{\operatorname{Re}\left(\operatorname{per}\left(\operatorname{G}\left(u\right)\right)\right)}{24} \land\\(\operatorname{Re}\left(\operatorname{per}\left(\operatorname{G}\left(u\right)\right)\right)=\frac{8}{3} \Leftrightarrow \forall i, j, i \neq j \Rightarrow \left|\langle u_{i}, u_{j} \rangle_{\mathbb{C}}\right|^{2}=\frac{1}{3})\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/PureState/RankTwoGramPermanentFour.permanent_gram_four_ge` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Haakan Hedenmalm and Song-Yan Xie (2026). *Exponential Green energies, quantization, and minimizers on compact Riemann surfaces*. DOI: [10.48550/arXiv.2610.15004](https://doi.org/10.48550/arXiv.2610.15004). URL: <https://arxiv.org/abs/2610.15004v2>.

*Commentary.*

Let s be the sum of the four Bloch vectors. For each perfect matching ij | kl let m be the sum and d the difference of its two inner products, and let v be the signed sum with the signs of i, j positive and those of k, l negative. Since the Bloch vectors have length one, the inner product of s and v is 2d, so the Cauchy-Schwarz inequality gives 4d^2 at most |s|^2 |v|^2. The squared lengths of s and of the three signed sums add up to 16. Expressing T through the sums m and differences d, the normalised permanent minus the quadratic polynomial in |s|^2 is a positive multiple of the squared differences of the three numbers m plus the three Cauchy-Schwarz defects, hence nonnegative. If the permanent equals 8/3, then s is zero, every d vanishes and the three numbers m agree, so all six inner products are -1/3 and all squared overlaps are 1/3. Conversely these values give 8/3. Equal squared overlaps 1/3 mean that the Bloch vectors are the vertices of a regular tetrahedron. The unit-length hypothesis cannot be dropped here or in the two formulas above: for the zero family every Gram entry and every Bloch vector is zero, so the permanent is 0, while the formulas would give 1/4 and 5/16 and the bound 8/3.

**Theorem 1.5 (The bound is attained).**

$$\operatorname{IsLeast}\left(\{r: \mathbb{R} \mid \exists u: \operatorname{Fin}\left(4\right) \to \mathbb{C}^{2}, (\forall i, \left\lVert u_{i} \right\rVert=1) \land \operatorname{per}\left(\operatorname{G}\left(u\right)\right)=r\}, \frac{8}{3}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/PureState/RankTwoGramPermanentFour.isLeast_permanent_gram_four` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Haakan Hedenmalm and Song-Yan Xie (2026). *Exponential Green energies, quantization, and minimizers on compact Riemann surfaces*. DOI: [10.48550/arXiv.2610.15004](https://doi.org/10.48550/arXiv.2610.15004). URL: <https://arxiv.org/abs/2610.15004v2>.

*Commentary.*

The bound is sharp. The vector (1, 0) together with the three vectors whose first coordinate is the square root of 1/3 and whose second coordinate is the square root of 1/3 times 1 + i times a cube root of unity has all six squared overlaps equal to 1/3, so the equality case of the lower bound applies.

## References

- Truth anchor: `D5/S3/Quantum/PureState/RankTwoGramPermanentFour.bloch`
- Truth anchor: `D5/S3/Quantum/PureState/RankTwoGramPermanentFour.isLeast_permanent_gram_four`
- Truth anchor: `D5/S3/Quantum/PureState/RankTwoGramPermanentFour.permanent_gram_four`
- Truth anchor: `D5/S3/Quantum/PureState/RankTwoGramPermanentFour.permanent_gram_four_ge`
- Truth anchor: `D5/S3/Quantum/PureState/RankTwoGramPermanentFour.permanent_gram_three`
- Dependency: [D5/S3/Quantum/AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralDenominatorUpper](../AURICOmega/RetainedChildReadout/UnboundedChild/TetrahedralDenominatorUpper.md)
