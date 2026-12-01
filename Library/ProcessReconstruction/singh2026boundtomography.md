---
bibkey: singh2026boundtomography
authors: Gurvir Singh
year: 2026
title: Ancilla Assisted Quantum Process Tomography using Bound entangled states
doi: null
url: https://arxiv.org/abs/2605.19182v3
claim: "Sections III and V describe a faithful 4 × 4 PPT probe. Section V reports its smallest realignment singular value 1/12 and proves the same-dimension separable benchmark 1/[d(d+1)] in Proposition 5."
strata_touched:
  - D5/S3/Quantum/ProcessReconstruction/PauliDiagonalPPTTomography
  - D5/S3/Quantum/ProcessReconstruction/PauliDiagonalPPTSharp
license: citation-only
triage: anchor
---

# Ancilla Assisted Quantum Process Tomography using Bound entangled states

The least realignment singular value measures the smallest output-state
Hilbert–Schmidt separation per unit Hilbert–Schmidt separation of the
unnormalized channel Choi matrices. Actual CPTP pairs can attain this
direction through a trace-annihilating rank-one perturbation of the
strictly positive depolarizing Choi matrix. This uses a channel difference
realization as in Caiaffa–Piani and Lie–Jeong.

For Pauli-diagonal PPT probes an anticommuting Pauli pair and its product
give three Bell correlations whose absolute values sum to at most one.
Positivity before and after partial transpose supplies the eight joint
sign inequalities. This yields an upper bound of 1/(3d) on the least
singular value. The published rank-six Bell-lattice probe attains 1/12
at d=4. It also attains the same-class realignment trace norm upper
bound 3/2, obtained by summing the anticommuting-triple inequalities.
The probe is locally unitarily equivalent to the earlier state of
Benatti, Floreanini and Piani. Singh's v3 gives the probe's least
singular value, the separable upper bound and their benchmark comparison.
The broader PPT optimization in Lukács et al. Table 2 is numerical.
The analytic upper bound recorded here covers the Pauli-diagonal
class.

## Sharp relation between CCNR violation and reconstruction

Section VI asks whether every PPT entangled state maximizing the
realignment trace norm has full operator Schmidt rank. For the
$4\times4$ Bell Pauli-diagonal class the repository proves
\[
 \|\mathcal R(\rho)\|_1\le \frac54+3\sigma_{\min}(\mathcal R(\rho)).
\]
Equality is attained throughout $0\le\sigma_{\min}\le 1/12$.
Consequently the largest realignment trace norm of a probe in this
class that fails to identify some processes is $5/4$. The earlier
six-Bell probe has norm $3/2$ and least singular value $1/12$.
[Singh, Sec. VI](https://arxiv.org/html/2605.19182v3#S6.p4.1)

The proof labels the fifteen nonidentity Paulis by edges of a
six-vertex set. Positivity in the Bell basis gives the even-parity
sign tests, and positivity after partial transpose gives the odd-parity
tests with the opposite sign. For a fixed edge, averaging the four
choices of its endpoint signs bounds the two sets of incident
coefficients and the coefficients on the remaining four vertices.
Pairing opposite edges on those four vertices gives the bound
$4+3|t|$ on the sum of the fifteen absolute Pauli coefficients, where
$t$ is the coefficient of the fixed edge. The identity coefficient
is one, and each coefficient contributes its absolute value divided
by four to the trace norm. Choosing the edge of least magnitude gives
the stated inequality. The code checks both the Bell tests and the
singular-value normalization for the actual density matrix.
[Müller-Hermes, Def. 4.1](https://arxiv.org/abs/2006.14543v1)

For $3/4\le a\le1$, mix the six-Bell probe with weight $a$ and a
uniform four-Bell probe with weight $1-a$. The trace norm and least
singular value are $1/2+a$ and $a/3-1/4$. This gives an attaining state
for each least singular value in the interval. The previously published
six-Bell state attains the upper endpoint. In this restricted class
every CCNR maximizer has least singular value $1/12$, hence full
operator Schmidt rank. The cited literature supplies the Bell-lattice
constraints and the attaining endpoint. Priority for the sharp relation
over the whole interval remains unverified, and optimization over
the full PPT set remains open.
[Six-Bell probe, Appendix F](https://arxiv.org/html/2206.02820v5#A6)

## Verified locator

[Pinned arXiv record](https://arxiv.org/abs/2605.19182v3).
[Singh's conditioning definitions and separable bound](https://arxiv.org/html/2605.19182v3#Thmdefinition5).
[Finite Bell-lattice PPT probe](https://arxiv.org/pdf/quant-ph/0401146v1#page=11).
[Lukács et al. numerical CCNR comparison](https://arxiv.org/html/2206.02820v5#S5.T2).
[Caiaffa–Piani](https://arxiv.org/abs/1808.10835v1).
[Lie–Jeong](https://arxiv.org/abs/2206.05899v1).
