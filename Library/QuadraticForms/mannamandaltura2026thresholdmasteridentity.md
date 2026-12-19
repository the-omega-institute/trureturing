---
bibkey: mannamandaltura2026thresholdmasteridentity
authors: Pallabi Manna; Santanu Mandal; Fernando C. Tura
year: 2026
title: "The Spectral Theory of Threshold Graphs: A Survey"
doi: null
url: https://arxiv.org/pdf/2610.22838v1
claim: "Conjecture 13.9 proposes an equivalence between unconditional integrality together with spectral determination on threshold graphs and the affine form M(G) = αL(G) + βJ + γI. Conjecture 13.6 proposes a cubic integrality condition and infinitely many integral four-run eccentricity spectra, including a specific printed triple."
strata_touched:
  - D5/S3/Combinatorics/SpectralGraph/MannaMandalTuraDegreeMatrixRefutation
  - D5/S3/Combinatorics/SpectralGraph/MannaMandalTuraThresholdIntegrality
license: citation-only
triage: anchor
---

# Master-identity criterion for threshold graph matrices

Conjecture 13.9, Section 13.4, printed p. 18, arXiv:2610.22838v1 states

> **Conjecture 13.9 (Master-identity criterion).** A graph matrix $M(G)$ is both always-integral and spectrally determining for threshold graphs if and only if $M(G)$ is an affine function of $L(G)$ and $J$ alone (i.e. $M(G)=\alpha L(G)+\beta J+\gamma I$ for scalars $\alpha,\beta,\gamma$, as is the case for $L$ itself and, via Proposition 7.3, for $D^L$).

Section 1, printed p. 1, defines finite threshold graphs by starting with one
vertex and repeatedly adding a vertex isolated from or adjacent to every
vertex already present. Section 2, printed p. 4, adopts connected threshold
graphs and writes $\operatorname{Deg}(G)$ for the diagonal degree matrix and
$L(G)=\operatorname{Deg}(G)-A(G)$ for the ordinary Laplacian. In the affine
form, $J$ is all ones and $I$ is the identity.

The specialization uses the source's own $\operatorname{Deg}(G)$, over the
reals. Spectral determination compares eigenvalue multisets with algebraic
multiplicity. The existential real coefficients are inside the graph
quantifier. The conjecture's wording is about a graph matrix $M(G)$.
Tables 1 and 3 organize examples surveyed in the paper.

The classical degree-sequence reconstruction is credited to Václav Chvátal
and Peter L. Hammer, *Aggregation of inequalities in integer programming*,
Annals of Discrete Mathematics **1** (1977), 145–162, reference [21] in
the survey. Their creation-sequence description applies also to the
disconnected intermediate graphs obtained by deleting the last addition.

Open Problem 15.6, Section 15, printed p. 21, asks for a structural criterion
predicting spectral determination. It is a separate question.

## Verified locator

- arXiv v1, Section 13.4, Conjecture 13.9 (Master-identity criterion), PDF page 18. [Conjecture](https://arxiv.org/pdf/2610.22838v1#page=18)

## Four-run eccentricity integrality

In the four-run case, Theorem 13.5 gives the splitting of the final
dominating clique for the maximum-endpoint eccentricity matrix.
For each pair of vertices the entry retains their shortest-path distance
exactly when it equals the maximum of their eccentricities, and is zero
otherwise. Conjecture 13.6 asserts a cubic condition for the remaining
three runs, infinitely many solutions and the specific example (7,5,6)
with arbitrary positive final run size. Both appear in §13.2 on PDF page 17.
[PDF page 17](https://arxiv.org/pdf/2610.22838v1#page=17)

For the positive creation pattern 0ᵃ1ᵇ0ᶜ1ᵗ, the three-run quotient is twice
the matrix with rows (a−1,0,c), (0,0,c), (a,b,c−1). The characteristic
polynomial in the half-eigenvalue is monic over the integers. The
complete integer splitting criterion, singleton case, infinite family
indexed by k≥1, and obstruction to the printed example are proved in
`D5/S3/Combinatorics/SpectralGraph/MannaMandalTuraThresholdIntegrality`.

- [Theorem 13.5](https://arxiv.org/html/2610.22838v1#S13.Thmtheorem5)
- [Conjecture 13.6](https://arxiv.org/html/2610.22838v1#S13.Thmtheorem6)
