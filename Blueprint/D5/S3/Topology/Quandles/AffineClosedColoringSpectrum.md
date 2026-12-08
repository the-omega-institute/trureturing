# Affine Two-Strand Closed-Coloring Spectrum

## Abstract

Exact forward and inverse spectra of affine two-strand closure colorings, with fixed-scalar block collisions.

**Definition 1.1 (Affine quandle).**

Lean statement: `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.affineQuandle`

*Formalization.* `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.affineQuandle` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Pedro Lopes (2008). *Sequences of Knots and Their Limits*. URL: <https://arxiv.org/abs/0801.3901>.

*Commentary.*

The transport t is an invertible linear map over a field K. The action is x+t(y−x), and its inverse fixes x and applies the inverse transport to the difference. Linearity proves self-distributivity and the affine action fixes its first argument.

**Definition 1.2 (Geometric-sum operator).**

Lean statement: `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.geometricSum`

*Formalization.* `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.geometricSum` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For each natural k, sum the first k powers of the signed linear transport T=−t. The sum at k=0 is zero.

**Definition 1.3 (Two-strand generator).**

Lean statement: `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.generator`

*Formalization.* `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.generator` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The positive last generator obtained by adding a strand to the one-strand group is the unique adjacent generator in the repository Artin presentation.

**Definition 1.4 (Closed-coloring coordinates).**

Lean statement: `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.closedColoringEquiv`

*Formalization.* `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.closedColoringEquiv` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Pedro Lopes (2008). *Sequences of Knots and Their Limits*. URL: <https://arxiv.org/abs/0801.3901>.

*Commentary.*

The actual fixed-coloring subtype of the kth power of the existing braid action is equivalent to V times the kernel of the geometric sum. The coordinates are (y,x−y). Their single-step change is (y+d,Td). Induction gives the sum in the first coordinate and T^k in the second. The telescoping identity (T−1)S_k=T^k−1 makes the second fixed equation follow from the first.

**Definition 1.5 (Closure count).**

Lean statement: `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.closedCount`

*Formalization.* `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.closedCount` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This is the repository coloringCount evaluated at the two-strand generator power with the affine quandle instance.

**Theorem 1.6 (Exact count at every integer Artin power).**

Lean statement: `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.coloring_count_zpow`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.coloring_count_zpow` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At any integer power k of the actual generator, the number of closed colorings is q to the power dim V + dim ker S_|k|(T). For k<0 the inverse permutation fixes exactly the same boundary colors as the positive absolute power. At k=0 the geometric sum is zero and its kernel is V, so the count is q to the power 2 dim V.

**Theorem 1.7 (Exact geometric-sum count).**

Lean statement: `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.coloring_count_eq`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.coloring_count_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Pedro Lopes (2008). *Sequences of Knots and Their Limits*. URL: <https://arxiv.org/abs/0801.3901>.

*Acknowledgement.* Jagdeep Basi; Carmen Caprau (2021). *Quandle Coloring Quivers of (p, 2)-Torus Links*. URL: <https://arxiv.org/abs/2112.05297>.

*Commentary.*

Over a fixed finite field of size q and a finite-dimensional color module, the count is q to the power dim V + dim ker S_k(T). The equivalence includes k=0, which gives q to the power 2 dim V.

**Definition 1.8 (Actual primary coordinates).**

Lean statement: `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.PrimaryDecomposition`

*Formalization.* `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.PrimaryDecomposition` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Bernard Elspas (1959). *The Theory of Autonomous Linear Sequential Networks*. DOI: [10.1109/TCT.1959.1086506](https://doi.org/10.1109/TCT.1959.1086506). URL: <https://doi.org/10.1109/TCT.1959.1086506>.

*Commentary.*

A finite index type labels irreducible polynomial factors f_i and natural sizes e_i. The coordinates are a polynomial-linear equivalence from V with X acting as −t to the product of K[X]/(f_i^e_i). Zero-size factors give the zero-dimensional quotient.

**Theorem 1.9 (Existence of primary coordinates).**

Lean statement: `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.exists_primary_decomposition`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.exists_primary_decomposition` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Bernard Elspas (1959). *The Theory of Autonomous Linear Sequential Networks*. DOI: [10.1109/TCT.1959.1086506](https://doi.org/10.1109/TCT.1959.1086506). URL: <https://doi.org/10.1109/TCT.1959.1086506>.

*Commentary.*

Cayley–Hamilton makes the finite polynomial module torsion. The pinned PID decomposition theorem supplies cyclic prime-power factors and an equivalence, which is reindexed by a finite index.

**Theorem 1.10 (Cyclic quotient kernel count).**

Lean statement: `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.coloring_count_primary`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.coloring_count_primary` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Bernard Elspas (1959). *The Theory of Autonomous Linear Sequential Networks*. DOI: [10.1109/TCT.1959.1086506](https://doi.org/10.1109/TCT.1959.1086506). URL: <https://doi.org/10.1109/TCT.1959.1086506>.

*Commentary.*

Each cyclic quotient contributes the degree of gcd(f_i^e_i,S_k). Multiplication by S_k on the quotient has range equal to the ideal generated by its residue. The quotient by this range is the quotient by the sum of the two principal ideals. Rank-nullity identifies its dimension with the kernel dimension.

**Definition 1.11 (Root order).**

Lean statement: `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.rootOrder`

*Formalization.* `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.rootOrder` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Bernard Elspas (1959). *The Theory of Autonomous Linear Sequential Networks*. DOI: [10.1109/TCT.1959.1086506](https://doi.org/10.1109/TCT.1959.1086506). URL: <https://doi.org/10.1109/TCT.1959.1086506>.

*Commentary.*

The order is the multiplicative order of X in the quotient by the irreducible factor, where the residue of X is a root. A root order divides u precisely when the factor divides X^u−1.

**Theorem 1.12 (Orders of positive-size primary factors).**

Lean statement: `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.primary_root_order`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.primary_root_order` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Bernard Elspas (1959). *The Theory of Autonomous Linear Sequential Networks*. DOI: [10.1109/TCT.1959.1086506](https://doi.org/10.1109/TCT.1959.1086506). URL: <https://doi.org/10.1109/TCT.1959.1086506>.

*Commentary.*

For every block of positive size in an actual decomposition, the distinguished root is nonzero and has positive order coprime to the characteristic. The signed automorphism has a positive finite period n. Its annihilator X^n−1 kills the unit in every cyclic quotient, so each positive-size factor divides X^n−1. In characteristic p, a p-divisible root order would give a shorter period by Frobenius.

**Definition 1.13 (Truncated primary-size profile).**

Lean statement: `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.primarySize`

*Formalization.* `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.primarySize` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Bernard Elspas (1959). *The Theory of Autonomous Linear Sequential Networks*. DOI: [10.1109/TCT.1959.1086506](https://doi.org/10.1109/TCT.1959.1086506). URL: <https://doi.org/10.1109/TCT.1959.1086506>.

*Commentary.*

At order m and depth b, sum deg(f_i) times min(e_i,b) for blocks whose irreducible root has order m. The weight is the number of conjugate roots for the finite-field irreducible.

**Theorem 1.14 (Sampled primary formula).**

Lean statement: `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.coloring_count_sampled`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.coloring_count_sampled` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Bernard Elspas (1959). *The Theory of Autonomous Linear Sequential Networks*. DOI: [10.1109/TCT.1959.1086506](https://doi.org/10.1109/TCT.1959.1086506). URL: <https://doi.org/10.1109/TCT.1959.1086506>.

*Commentary.*

For a prime characteristic p and u not divisible by p, the count at k=p^a u has exponent dim V + N_1(p^a−1) + the sum of N_m(p^a) over divisors m of u other than 1. Frobenius and separability give the multiplicities in X^k−1. Dividing by X−1 removes a single order-one factor.

**Theorem 1.15 (Inverse classification of the sampled table).**

Lean statement: `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.closed_count_eq_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.closed_count_eq_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Bernard Elspas (1959). *The Theory of Autonomous Linear Sequential Networks*. DOI: [10.1109/TCT.1959.1086506](https://doi.org/10.1109/TCT.1959.1086506). URL: <https://doi.org/10.1109/TCT.1959.1086506>.

*Commentary.*

For two transports over the same finite field and any actual primary coordinates, equality of counts at every positive power is equivalent to equality of dimensions, order-one entries at p^a−1, and entries at p^a for every m>1 prime to p. The k=1 count gives dimension. The powers p^a give order-one entries. Divisor Möbius inversion on the divisor-closed set of orders prime to p gives the remaining entries. Conversely every positive integer decomposes as p^a u with p not dividing u.

**Definition 1.16 (Fixed scalar block space).**

Lean statement: `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.BlockSpace`

*Formalization.* `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.BlockSpace` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For a nonzero scalar and a finite family of sizes e_i, the actual vector space is the product of cyclic quotients by (X−λ)^e_i. The dimension is the sum of sizes.

**Definition 1.17 (Fixed scalar invertible transport).**

Lean statement: `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.blockTransport`

*Formalization.* `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.blockTransport` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The signed transport is multiplication by the residue of X in every cyclic quotient. Coprimality with X−λ makes X a unit, even for a size-zero quotient. The quandle transport is its negative.

**Definition 1.18 (Linear similarity).**

Lean statement: `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.LinearlySimilar`

*Formalization.* `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.LinearlySimilar` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

An invertible K-linear map must intertwine the transports on every vector. Negating both transports preserves this condition.

**Definition 1.19 (Fixed scalar spectrum).**

Lean statement: `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.FixedScalarSpectrum`

*Formalization.* `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.FixedScalarSpectrum` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The characteristic polynomial of the signed transport splits over the base field, and every eigenvalue equals the chosen nonzero scalar. This includes dimension zero, where the characteristic polynomial is one.

**Theorem 1.20 (Spectrum of the actual cyclic blocks).**

Lean statement: `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.block_fixed_scalar_spectrum`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.block_fixed_scalar_spectrum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A power of X−λ annihilates every coordinate of the cyclic model, including size-zero factors. The shifted signed transport is therefore nilpotent, so its characteristic polynomial is a power of X and shifting back gives the fixed scalar spectrum.

**Theorem 1.21 (Characterization by positive-size cyclic blocks).**

Lean statement: `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.fixed_scalar_blocks`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.fixed_scalar_blocks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Bernard Elspas (1959). *The Theory of Autonomous Linear Sequential Networks*. DOI: [10.1109/TCT.1959.1086506](https://doi.org/10.1109/TCT.1959.1086506). URL: <https://doi.org/10.1109/TCT.1959.1086506>.

*Commentary.*

The fixed scalar spectrum is equivalent to linear similarity with an actual positive-size cyclic block model. Cayley–Hamilton makes every positive-size irreducible factor divide a power of X−λ, hence each such factor is associated to X−λ. Removing the trivial size-zero quotients and identifying equal principal ideals gives a polynomial-linear equivalence that intertwines the transports. Conversely, linear conjugacy preserves the characteristic polynomial of the signed operator.

**Theorem 1.22 (Collision across a missed sample depth).**

Lean statement: `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.missed_depth_collision`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.missed_depth_collision` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If b+1 is never a sampled depth for a fixed scalar, the two block families (b+2,b) and (b+1,b+1) have dimension 2(b+1) and equal closure counts at every positive power. Their kernels at depth b+1 have different dimensions, so no linear conjugacy exists. A zero-size block can be omitted.

**Theorem 1.23 (Reconstruction below the collision dimension).**

Lean statement: `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.fixed_scalar_similarity_below_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.fixed_scalar_similarity_below_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For positive block sizes at a fixed nonzero scalar, if every positive depth through b occurs among the samples, identical closure counts in dimension below 2(b+1) force linear similarity. Successive truncated-sum differences count blocks exceeding each depth. Below the dimension threshold at most one block exceeds b, and its length is determined by the residual dimension. The recovered multiplicities give a size-preserving reindexing of the cyclic factors and hence an intertwining linear equivalence.

**Theorem 1.24 (Reconstruction for arbitrary fixed-scalar transports).**

Lean statement: `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.fixed_scalar_reconstruction`

*Proof.* Machine-checked in Lean as `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.fixed_scalar_reconstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For arbitrary transports with this fixed scalar spectrum, the same samples and strict dimension bound force linear similarity. Their actual block presentations preserve dimension and every geometric-sum kernel, so the reconstructed block conjugacy transports back to the original operators. The collision families at dimension 2(b+1) themselves have the required fixed scalar spectrum.

## References

- Truth anchor: `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.BlockSpace`
- Truth anchor: `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.FixedScalarSpectrum`
- Truth anchor: `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.LinearlySimilar`
- Truth anchor: `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.PrimaryDecomposition`
- Truth anchor: `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.affineQuandle`
- Truth anchor: `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.blockTransport`
- Truth anchor: `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.block_fixed_scalar_spectrum`
- Truth anchor: `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.closedColoringEquiv`
- Truth anchor: `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.closedCount`
- Truth anchor: `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.closed_count_eq_iff`
- Truth anchor: `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.coloring_count_eq`
- Truth anchor: `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.coloring_count_primary`
- Truth anchor: `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.coloring_count_sampled`
- Truth anchor: `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.coloring_count_zpow`
- Truth anchor: `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.exists_primary_decomposition`
- Truth anchor: `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.fixed_scalar_blocks`
- Truth anchor: `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.fixed_scalar_reconstruction`
- Truth anchor: `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.fixed_scalar_similarity_below_gap`
- Truth anchor: `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.generator`
- Truth anchor: `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.geometricSum`
- Truth anchor: `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.missed_depth_collision`
- Truth anchor: `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.primarySize`
- Truth anchor: `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.primary_root_order`
- Truth anchor: `D5/S3/Topology/Quandles/AffineClosedColoringSpectrum.rootOrder`
- Dependency: [D5/S3/Topology/QuandleMarkovColoring](../QuandleMarkovColoring.md)
