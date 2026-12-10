# Orthogonal Records and Pointer Information

## Abstract

Orthogonal fragment records retain the entire classical entropy of a pointer distribution, conditional on the supplied record structure.

Let p be any finite probability distribution and rho_i any fragment density states. The physical hypothesis is explicit: rho_i rho_j = 0 for i != j. No observer assumption is claimed to imply this record structure. Zero weights and singular density states are allowed.

**Theorem 1.1 (Entropy of an orthogonal mixture).**

$$\operatorname{Orthogonal}\left(\rho\right) \Rightarrow \operatorname{S}\left(\operatorname{mixture}\left(p, \rho\right)\right) = \operatorname{H}\left(p\right) + \operatorname{WeightedEntropy}\left(p, \rho\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/OrthogonalRecordEntropy.orthogonal_mixture_entropy` (`✓ std3`). ∎

*Citation.* Thao P. Le and Alexandra Olaya-Castro (2019). *Strong Quantum Darwinism and Strong Independence is equivalent to Spectrum Broadcast Structure*. URL: <https://arxiv.org/html/1803.08936>.

*Commentary.*

For the mixture sum_i p_i rho_i, its von Neumann entropy equals H(p) plus sum_i p_i S(rho_i). WeightedEntropy denotes that latter finite sum. Orthogonal positive operators are the positive and negative parts of their difference. Functional calculus and the scalar product identity for negative x log x give the decomposition.

**Theorem 1.2 (Entropy of a classical pointer with arbitrary quantum fragments).**

$$\operatorname{S}\left(\operatorname{recordState}\left(p, \rho\right)\right) = \operatorname{H}\left(p\right) + \operatorname{WeightedEntropy}\left(p, \rho\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/OrthogonalRecordEntropy.entropy_recordState` (`✓ std3`). ∎

*Citation.* Thao P. Le and Alexandra Olaya-Castro (2019). *Strong Quantum Darwinism and Strong Independence is equivalent to Spectrum Broadcast Structure*. URL: <https://arxiv.org/html/1803.08936>.

*Commentary.*

For arbitrary fragment densities rho_i, the whole states |i><i| tensor rho_i are pairwise orthogonal because the pointer states are orthogonal. Thus the record entropy is H(p) plus sum_i p_i S(rho_i), without requiring orthogonality of the fragment states. Zero weights and singular fragment states are included.

For a low-energy projection, the two sectors are orthogonal on the measured system. Their side-information marginals can coincide. With discarded weight q and sector marginal entropies Sₗ and Sₕ, the largest conditional entropy error over joint states with those sector marginals is h(q) + q(Sₗ + Sₕ). Purifying the low sector and taking the high sector independent of the same side-information marginal gives equality. The Library entry for Tu and colleagues gives the analytic energy-constrained optimization and its scope.

A memory of dimension r restricts the Schmidt rank in each pure discarded branch to r. Its maximum entropy per unit of energy is the Gibbs parameter at which the partition sum of the first r discarded levels equals one. This controls the negative signed conditional entropy error up to terms from the sector flag and the retained sector. The energy spectrum and the memory dimension are specified separately from the sector observation.

For pure inputs, the maximum negative signed error is the Gibbs entropy envelope on one ground vector and the first r − 1 available discarded levels. If the discarded sector is nonempty and the energy budget is positive, a second retained eigenvector allows a rank-two input to exceed this maximum. With a fixed joint retained block of rank k, a mixed optimizer can be chosen with rank k and at most rk discarded system directions on the lowest discarded energies.

A fixed retained block gives two spectral bounds for the negative signed error. Merging the discarded weight into the largest retained eigenvalue minimizes the input entropy. Raising the smallest memory eigenvalues to a common floor maximizes the memory entropy. Both bounds are attained exactly when the available tail energy can realize the resulting memory spectrum as a pure tail. With one accessible tail direction the two spectra are coupled by the same singular values, which give an exact optimization via a scalar equation.

With a qubit memory and a fixed retained block, a pure discarded block attains the exact optimum at every feasible energy. The first discarded energy gap limits the smaller Schmidt weight. The optimizer raises that weight until the memory marginal is balanced or the energy budget is exhausted. Mixed discarded blocks can tie only when one discarded system direction is accessible and the retained joint and memory spectra are both uniform on two levels.

For a rank-two retained block with pure qutrit memory and two discarded system modes, an explicit two-qubit marginal construction gives the sharp entropy error at every energy and discarded probability. The optimum comes from endpoints and roots of polynomials of degree at most three. At discarded weight at most two thirds, the first energy gap gives a closed-form transition between necessarily mixed tails and pure attainment. At discarded weight nine tenths, a mixed tail can still strictly improve on all pure tails at that transition budget.

For a uniform rank-N retained block with pure memory of dimension N + 1, a bound s on the joint tail rank repeats each tail energy s times. The Gibbs entropy on the N lowest resulting energies, or all of them when fewer exist, is the exact first-order entropy coefficient after subtracting the binary mixing entropy. The first excitation gap then gives positive energy budgets where every optimum needs joint tail rank at least N. A rank-N completion attains the first-order optimum using only the lowest energy direction.

**Theorem 1.3 (The fragment carries all pointer information).**

$$\operatorname{Orthogonal}\left(\rho\right) \Rightarrow \operatorname{quantumMutualInformation}\left(\operatorname{recordState}\left(p, \rho\right)\right) = \operatorname{H}\left(p\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Quantum/Information/OrthogonalRecordEntropy.orthogonal_record_trace_gives_sbs_consensus` (`✓ std3`). ∎

*Citation.* Thao P. Le and Alexandra Olaya-Castro (2019). *Strong Quantum Darwinism and Strong Independence is equivalent to Spectrum Broadcast Structure*. URL: <https://arxiv.org/html/1803.08936>.

*Commentary.*

The joint state is sum_i p_i |i><i| tensor rho_i. Its system marginal is the diagonal pointer distribution and its fragment marginal is the mixture. Both marginals are computed by partial trace. Applying the entropy decomposition to the joint state and fragment gives I = H(p). This equality is the information content of the conditional result; measurement instruments and multi-observer protocols are outside scope.

## References

- Truth anchor: `D5/S3/Quantum/Information/OrthogonalRecordEntropy.entropy_recordState`
- Truth anchor: `D5/S3/Quantum/Information/OrthogonalRecordEntropy.orthogonal_mixture_entropy`
- Truth anchor: `D5/S3/Quantum/Information/OrthogonalRecordEntropy.orthogonal_record_trace_gives_sbs_consensus`
- Dependency: [D5/S3/Entropy/MaxEntropy](../../Entropy/MaxEntropy.md)
- Dependency: [D5/S3/Quantum/Information/PartialTraceMutualInformation](PartialTraceMutualInformation.md)
