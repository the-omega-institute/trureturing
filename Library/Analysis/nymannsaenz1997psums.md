---
bibkey: nymannsaenz1997psums
authors: J. E. Nymann and Ricardo A. Sáenz
year: 1997
title: The topological structure of the set of P-sums of a sequence
doi: 10.5486/pmd.1997.1808
url: https://publi.math.unideb.hu/paper/369/download/
claim: Theorem 2.3 proves perfectness of the set of P-sums for the paper's coefficient sequences and a finite alphabet with at least two distinct digits.
strata_touched:
  - D5/S3/Topology/Measures
license: citation-only
triage: anchor
---

# Perfectness of sets of P-sums

## Verified locator

- Publisher DOI: https://doi.org/10.5486/pmd.1997.1808
- Publisher PDF: https://publi.math.unideb.hu/paper/369/download/
- Publ. Math. Debrecen 50 (3–4), pp. 305–316, Theorem 2.3 on p. 308.

Theorem 2.3 proves that $S(P,\lambda)$ is perfect for the paper's
absolutely summable real sequence $\lambda$, with
$|\lambda_n|\ge |\lambda_{n+1}|>0$. Its proof uses at least two
distinct digits in the finite alphabet $P$: the bound uses
$p_N-p_0>0$, and a different digit must be available at the selected
index. Given a representation of a point, changing one digit at a
late index changes that sum by a nonzero amount tending to zero.
The article separately proves closedness.

The Lean refutation reuses the no-isolated-points argument at zero
when nonzero coefficients occur arbitrarily late, with arbitrary
coefficient order. For eventually zero coefficients it uses finiteness
of the set of finite digit patterns. The exact planar section
$\{0\}\cup[1,2]$ is established separately in the formal proof.
[Formal source](../../D5/S3/Topology/Measures/KulaPlanarSectionRefutation.lean) ·
[Planar source note](kulanowakowski2024planar.md)
