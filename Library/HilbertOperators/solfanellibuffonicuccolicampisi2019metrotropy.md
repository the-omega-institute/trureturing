---
bibkey: solfanellibuffonicuccolicampisi2019metrotropy
authors: Andrea Solfanelli; Lorenzo Buffoni; Alessandro Cuccoli; Michele Campisi
year: 2019
title: "Maximal energy extraction via quantum measurement"
doi: 10.1088/1742-5468/ab3721
url: https://arxiv.org/abs/1905.10262v2
claim: "The paper defines metrotropy and states a stationary half-ergotropy bound. The stationary counterexample below refutes that bound, and the cyclic phase average gives the sharp replacement for each number of projectors."
strata_touched:
  - D5/S3/Quantum/Thermal/MetrotropyHalfErgotropyRefutation
license: citation-only
triage: anchor
---

# Solfanelli, Buffoni, Cuccoli and Campisi, Maximal energy extraction via quantum measurement

A. Solfanelli, L. Buffoni, A. Cuccoli and M. Campisi, J. Stat. Mech. (2019) 094003; arXiv:1905.10262v2. Quotations are from the v2 TeX source, with the source's macro `\Tr` kept as written.

The ergotropy $\mathcal W$ is "the maximal amount of energy that can be extracted by means of unitary operations", the minimum of the final energy $E'=\sum_kE_k\langle k|U\rho U^\dagger|k\rangle$ over unitaries subtracted from $E=\operatorname{Tr}H\rho$. The metrotropy $\mathcal M$ is "the maximal amount of energy that can be extracted from a finite quantum system by means of projective measurements": a measurement maps

> $$\rho' = \sum_k \pi_k \rho \pi_k$$

with a complete set of orthogonal projectors, assumed of rank one, $\pi_k=|\psi_k\rangle\langle\psi_k|$, and $\mathcal M=E-\min E'$. The paper asserts $\mathcal M\le\mathcal W/2$ for stationary states and obtains $\mathcal M\le\mathcal W$ in general. Section 3.1 asks the following question.

> Whether the relation $\mathcal M \leq \mathcal W/2$ holds in the case $[H,\rho]\neq 0$ remains an open question.

## Verified locator

Source: https://arxiv.org/abs/1905.10262v2
- DOI: https://doi.org/10.1088/1742-5468/ab3721 (Journal of Statistical Mechanics: Theory and Experiment 2019(9), article 094003; title, authors, journal, volume, issue and article number from Crossref).
- URL: https://arxiv.org/abs/1905.10262v2. The e-print member `Metrotropy02.tex` has 463 lines and md5 `b4f183679366c63deb7a0ae5399f2fc9`. Locations:
  - the abstract, l. 102; ergotropy, l. 130–157;
  - rank-one projective measurements, l. 164–175; the metrotropy formula, l. 272;
  - the remarks and the open question, l. 277–308.

## Stationary counterexample and sharp replacement

Take the Hamiltonian with energies 0, 1/4 and 1 and start in its
highest eigenstate. A Fourier basis measurement gives the maximally
mixed state, so it extracts 7/12 while the ergotropy is one. In the
argument before Eq. (33), the squared-modulus matrix of this Fourier
basis has no Birkhoff decomposition into pairwise complementary
permutations. A complementary family in dimension three has at most
two permutations, whereas the Fourier matrix has three positive
entries per row.

An m-outcome projective pinching is the average of m cyclic phase
conjugations, including the identity. The other m−1 energies are
bounded below by the passive energy. Thus the extracted energy is at
most (1−1/m) times the ergotropy, a sharp factor in every dimension
at least m. A pure input with positive ergotropy attains equality
exactly when the ground space has dimension at least m−1. For a
nondegenerate Hamiltonian and m at least three, the bound is strict
at positive ergotropy.

For a qutrit with energies 0, e and 1, the highest eigenstate has
metrotropy (4−3e)²/[24(1−e)] up to e=2/3 and 1/2 thereafter. The
middle eigenstate has metrotropy e/2. In the highest-state example
at e=1/4, the exact optimum is 169/288. Compressing the diagonal
outcome law to the orthogonal complement of the input reduces the
proof to a two-by-two eigenvalue problem.
[Proof, exact checks and formalization targets](https://github.com/the-omega-institute/trureturing-requests/issues/1778)

## Energy with fixed record probabilities

For a pure input with positive record probabilities p_j, the
Hamiltonian can be treated as an effect after imposing ground
energy zero and a spectral ceiling of one. When the initial
energy w is at most m² divided by the sum of 1/p_j, the smallest
final energy is w/m. Above this threshold a rank-one optimizing
Hamiltonian is selected by the positive eigenvalue of a rank-one
update of the negative diagonal outcome law. This is the lower
testing boundary for the pure input and its pinched state.

The outcome law supplies the Shannon entropy of the classical
record. Its ideal isothermal reset cost with a degenerate memory
and no side information uses that entropy and the bath
temperature. The measurement-induced system energy change uses
the specified Hamiltonian. The quasistatic engine of arXiv:2612.07367
further uses the gap ratios of two driven spectra, a prescribed
measurement and complete rethermalization.
[Testing-boundary derivation](https://github.com/the-omega-institute/trureturing-requests/issues/1778)
[Measurement engine, equations (49)–(50)](https://arxiv.org/html/2612.07367#S4.SS2)
[Conditional erasure](https://arxiv.org/abs/1009.1630)
