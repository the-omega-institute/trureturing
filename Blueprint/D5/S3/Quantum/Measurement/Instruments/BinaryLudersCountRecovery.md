# Population recovery from repeated binary Lüders measurements

## Abstract

For Quantum Geometry §2.1, fix the distinct, ordered eigenvalues of one binary effect in [0, 1].

Apply the two Lüders branches of the same effect at every step, with no intervening dynamics. For any string with k successes in N steps, the effects commute and the string effect is E^k (1 − E)^(N − k). The spectral theorem gives the probability by weighting each eigenvalue's contribution by the population of its eigenspace. There are N choose k such strings, giving the entries of the count-law matrix used below. Each population is physically realized by mixing one unit-vector state from each eigenspace. [Haapasalo, Heinosaari and Kuramochi, §6.2, Eq. (25) and proof of Theorem 2](https://arxiv.org/pdf/1603.04271#page=10)

Conditional on the spectral value, the string law is the classical repeated Bernoulli law. The inverse gain concerns deterministic recovery from the exact mixture of count laws and propagates errors in those laws. It applies to spectral populations. Sharp measurement by stochastic postprocessing has a separate criterion. [Haapasalo, Heinosaari and Kuramochi, Theorem 3](https://arxiv.org/pdf/1603.04271#page=11)

**Theorem 1.1 (First informative count length).**

$$\operatorname{Injective}(B_{N})\quad\Leftrightarrow\quad r\le N+1$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Instruments/BinaryLudersCountRecovery.informative_length` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For natural r and N and any strictly increasing list of r real nodes, B_N sends a population p to the vector of binomial-mixture coefficients. A population is a nonnegative vector whose entries sum to one. The output is a probability law for nodes in [0, 1]. Injective means that every two populations with equal images are equal. For an effect with r ≥ 1 spectral values, the first informative length is r − 1. For a scalar effect the spectral population is fixed, so zero steps suffice. Binomial expansion expresses every needed power moment as a linear functional of the counts. Distinct nodes then give injectivity by the finite moment theorem.

At a shorter length, choose the barycentric weight at a node as the reciprocal of the product of the differences from all other nodes. The leading-coefficient identity for Lagrange interpolation puts these weights in the kernel of the count matrix. Each column has total mass one, so the weights sum to zero. Normalizing their positive and negative parts gives two populations with identical count vectors and total variation one.

**Theorem 1.2 (Sharp inverse gain and attained modulus).**

$$A=\operatorname{min}\{C \mid \forall p,q, d(p,q)\le Cd(Bp,Bq)\}$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Measurement/Instruments/BinaryLudersCountRecovery.inverse_gain_and_modulus` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any strictly increasing list of r ≥ 2 real nodes, B is the square count matrix at length r − 1. The first minimum ranges over all real C for which the stated inequality holds for every pair p and q of populations. The budget maximum ranges over pairs of populations with count-vector distance at most s. In both displays, d is half the ℓ¹ distance. The least amplification A is the maximum distance between two columns of B⁻¹. The signed gain theorem gives the bound for mass-zero perturbations. The inverse preserves total mass, so normalizing the positive and negative parts of a maximizing column difference produces populations with distance one and count-vector distance 1/A.

$\forall s\ge 0,\quad\operatorname{max}\{d(p,q) \mid d(Bp,Bq)\le s\}=\operatorname{min}(1,As)$

At a nonnegative count-vector error budget s, interpolate between the attaining populations with weight min(1, A s). This realizes the exact capped modulus. [Ipsen and Selee, §3](https://doi.org/10.1137/090752948)

## References

- Truth anchor: `D5/S3/Quantum/Measurement/Instruments/BinaryLudersCountRecovery.informative_length`
- Truth anchor: `D5/S3/Quantum/Measurement/Instruments/BinaryLudersCountRecovery.inverse_gain_and_modulus`
- Dependency: [D5/S3/Analytic/GoldenTomography/FiniteVandermondeTomography](../../../Analytic/GoldenTomography/FiniteVandermondeTomography.md)
- Dependency: [D5/S3/TotalVariation/HeightReuseInverseGain](../../../TotalVariation/HeightReuseInverseGain.md)
