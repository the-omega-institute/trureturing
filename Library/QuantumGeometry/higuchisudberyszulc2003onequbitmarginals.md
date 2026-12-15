---
bibkey: higuchisudberyszulc2003onequbitmarginals
authors: A. Higuchi; A. Sudbery; J. Szulc
year: 2003
title: "One-qubit reduced states of a pure many-qubit state: polygon inequalities"
doi: 10.1103/PhysRevLett.90.107902
url: https://arxiv.org/abs/quant-ph/0209085
claim: "The smaller eigenvalues of the one-qubit marginals of a pure n-qubit state satisfy the polygon inequalities; for three qubits, the triangle inequalities."
strata_touched:
  - D5/S3/Quantum/ThreeQubitMarginalTriangle
license: citation-only
triage: anchor
---

## Verified locator

DOI: https://doi.org/10.1103/PhysRevLett.90.107902

Source: https://arxiv.org/abs/quant-ph/0209085

Title, authors and DOI were checked against the arXiv abstract page. The statement below was read from the arXiv PDF (3 pages); the published PRL pagination was not checked.

# One-qubit reduced states of a pure many-qubit state: polygon inequalities

## Statement used

Abstract:

> We show that a necessary and sufficient condition for a set of $n$ one-qubit mixed states to be the reduced states of a pure $n$-qubit state is that their smaller eigenvalues should satisfy polygon inequalities: no one of them can exceed the sum of the others.

Page 1, display (2), with the sentence that follows it:

$$\lambda_k \le \lambda_1 + \cdots + \lambda_{k-1} + \lambda_{k+1} + \cdots + \lambda_n$$

> where the eigenvalues of the density matrix ρk of the kth qubit are λk and 1−λk with λk ≤ 1/2.

The necessity proof begins "To prove the assertion (2), we expand the pure n-qubit state |Ψ⟩ in the Schmidt basis" and establishes λ1 ≤ λ2 + · · · + λn. The paper does not number this result as a theorem; cite it as display (2).

`D5/S3/Quantum/ThreeQubitMarginalTriangle` formalizes the necessity direction of (2) for n = 3, for arbitrary complex amplitudes, by a variational argument rather than the paper's Schmidt-basis expansion. The sufficiency direction is not formalized there.
