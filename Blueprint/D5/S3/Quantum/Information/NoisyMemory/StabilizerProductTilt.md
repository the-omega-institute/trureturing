# Reciprocal moments of Boolean product laws

## Abstract

Sharp reciprocal moments for paired product laws with bounded coordinate increments.

**Theorem 1.1 (Sharp bound from one-coordinate increments).**

Lean statement: `D5/S3/Quantum/Information/NoisyMemory/StabilizerProductTilt.product_average_mul_reciprocal_le`

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/NoisyMemory/StabilizerProductTilt.product_average_mul_reciprocal_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Miaojiang Chen; Wenjing Xiao; Haiqiang Chen; Jiarong Liang; Anfeng Liu; Zhenrong Zhang; Athanasios V. Vasilakos; Saif Al-Kuwari; Ahmed Farouk; H. Herbert Song (2026). *Noise threshold for learning with quantum memory*. DOI: [10.48550/arXiv.2611.34474](https://doi.org/10.48550/arXiv.2611.34474). URL: <https://arxiv.org/abs/2611.34474v1>.

*Commentary.*

Let f be positive on Boolean strings, with every change from zero to one increasing f by a factor in [1,2]. The expectation of f under independent inclusion rates p, multiplied by the expectation of its reciprocal under independent rates w, is bounded by the product of max(1,(1+pᵢ)(1−wᵢ/2)). The proof conditions on one bit and optimizes the ratio of its two conditional averages.

## One stabilizer generator under independent Pauli noise

Let P be a nonidentity Pauli string on a d-dimensional memory and let its marginal be W=(I+tP)/d, with |t|≤1. Each memory qubit has an independent physical Pauli channel, with squared attenuation sum sᵢ and κᵢ=(1+sᵢ)/2. The collision quantity in Chen et al. is at most the product of max(1,κᵢ). This includes the normalized one-generator stabilizer projector at either endpoint.

For a Pauli channel with possibly correlated errors, Eq. (12) reduces this marginal to the ordinary and commutation-signed collision sums of pairs of errors whose labels differ by zero or P. If α is the attenuation of P, the expression is convex in (1−t²α²)^(−1/2) for 0<|α|<1. Its maximum is attained at the center or one of the two projectors. The limiting cases use the inverse on the output support.

For independent noise the signed sums factor over sites. Above the threshold, replacing the two unsigned factors by the signed pair increases the sum of the products. The Gram determinant controls the absolute change of the second factor by the increase of the first. Below the threshold the physical Pauli spectrum is a convex combination of spectra on the unit sphere. Joint convexity of the sandwiched collision functional extends the bound. The analytic proof and formalization target are in request #1373.

## Local optimality on the Pauli noise threshold

Suppose each local attenuation triple lies on the unit sphere and all three absolute attenuations are strictly between zero and one. The maximally mixed joint marginal is a strict local maximum for the collision quantity. Channel covariance diagonalizes the Hessian in the Pauli basis. The signed product expansion over even subsets gives a strictly negative quadratic coefficient in every nonidentity Pauli direction. The neighbourhood may depend on the memory length and the local attenuation triples.

## Bell-diagonal memory below the Pauli noise threshold

For two independent physical Pauli channels, each with squared attenuation sum at most one, every marginal diagonal in the Bell basis aligned with the Pauli axes has collision at most one. The two channels may have different attenuation triples. The four pure Bell states attain one. If both spectra are on the unit sphere and neither is axial, the maximally mixed marginal is the only additional equality case.

The Bell-label convolution gives the actual output marginal. On the two threshold spheres, the collision deficit decomposes into weighted squares of inverse square-root differences and signed products of Bell Fourier moments. One direction can require absorption by its square term, while the other directions control a negative signed contribution. Joint convexity of the sandwiched collision extends the bound into each subthreshold region. The proof is recorded in request #1373.

## Two uses of the same Pauli channel

For every physical Pauli channel applied independently to both memory qubits, the maximum over aligned Bell-diagonal marginals is max(1,κ²), with κ equal to half of one plus the squared attenuation sum. Above threshold the uniform Bell marginal is the unique maximizer. Below threshold the four pure Bell marginals are the only maximizers.

Above threshold a comparison replaces the off-diagonal coefficient by the self-convolution of the Bell shift weights. A square absorbs any negative contribution when the product of the other two squared attenuations exceeds the squared attenuation in that direction. Positivity of the Pauli error law then controls the other possible negative direction through a weighted sum of the two remaining Fourier terms. The eigenvalues of the exact correction give the sharp bound and the equality condition. The proof is recorded in request #1373.

## Two different Pauli channels

For arbitrary unequal physical spectra, the conjectured product bound holds on every two-state Bell support. Near any pair of nonaxial threshold spectra, the exact maximum on the whole Bell simplex is max(1,κλκμ). The center has a strictly negative Hessian, all inward vertex derivatives are negative, and the remaining compact set has a strict gap.

Two symmetric Pauli facet spectra satisfy the product bound across both physical parameter intervals and every relative axis permutation. The upper rectangle uses an ordered-weight polynomial certificate for the arithmetic-geometric mean upper bound, and the lower square uses the exact signed correction.

The product κλκμ is the sharp collision bound for arbitrary Pauli error laws with peak probabilities at least (2/3, 3/4), (3/5, 7/8), or (5/8, 4/5), allowing the channels to be exchanged. The integer certificate groups negative coefficients of the Petz comparison into nonnegative quadratics. Uniform Bell weights are uniquely optimal, including at zero-probability boundaries.

A heterogeneous joint threshold max(1, κλκμ) fails even with strictly positive probabilities and Bell weights. For dephasing with peak 3/4 and a two-label Bell support along its axis, the sharp first peak cutoff for the product bound lies between 0.628802712 and 0.628802713. It comes from an exact maximization over the probability mass on that pair of Pauli labels. Request #1373 records the proofs.

When one qubit undergoes dephasing of strength η and the other has a physical Pauli channel with squared attenuation sum s, the collision is at most (1+η²) max(1,(1+s)/2) for every aligned Bell marginal. Uniform Bell weights attain equality for s≥1.

At the unitary endpoint, Cauchy–Schwarz reduces the bound to a ratio of convolutions, and a signed graph Laplacian gives the required comparison. The matrix tree theorem and the Fourier coefficients of its cofactor reduce positivity to four probability distributions. Their integer coefficient certificates close the endpoint. The parity-resolvent dephasing chord gives the bound at intermediate strength. The proof and certificate are recorded in request #1373.

## Two-qubit memory with maximally mixed local marginals

For two independent identical depolarizing channels, consider the memory marginals whose two local reductions equal I/2. A signed singular-value decomposition of the Pauli correlation matrix gives a Bell-diagonal marginal by local rotations. The channel is covariant under those rotations.

The optimal collision is max(1,κ²) with κ=(1+3η²)/2. The pure maximally entangled marginals attain the maximum below threshold, I/4 attains it above threshold, and both attain it on the threshold. The proof sums the Pauli error shifts in the Bell basis and bounds the reciprocal output eigenvalues by quadratic interpolation at fixed second moment. The proof and equality conditions are in request #1373.

## References

- Truth anchor: `D5/S3/Quantum/Information/NoisyMemory/StabilizerProductTilt.product_average_mul_reciprocal_le`
