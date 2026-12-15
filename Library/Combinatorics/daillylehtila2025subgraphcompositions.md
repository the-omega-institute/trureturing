---
bibkey: daillylehtila2025subgraphcompositions
authors: Antoine Dailly, Tuomo Lehtilä
year: 2025
title: "Reconstructing graphs with subgraph compositions"
doi: null
url: https://arxiv.org/pdf/2504.00169v1
claim: "Section 6 asks whether another subdivided star with arm lengths 1, k, and ℓ, where k > 1, is (sum)-reconstructable when ℓ can be large."
strata_touched:
  - D5/S3/Combinatorics/Graph/DaillyReconstruction/SpiderIncidence
  - D5/S3/Combinatorics/Graph/DaillyReconstruction/PolynomialKernel
  - D5/S3/Combinatorics/Graph/DaillyReconstruction/SumComposition
  - D5/S3/Combinatorics/Graph/DaillyReconstruction/LiteralSum
license: citation-only
triage: anchor
---

<!-- GID: D5/L/Combinatorics/daillylehtila2025subgraphcompositions -->

# Reconstructing graphs with subgraph compositions

## Verified locator

https://arxiv.org/pdf/2504.00169v1

The reference is arXiv:2504.00169v1, dated 31 March 2025.

- Definitions 1–2, p. 3. The source defines the multiset \(M(G)\) of the compositions of all connected induced subgraphs, the restriction \(M_t(G)\) to subgraphs on \(t\) vertices, and \(S_t(G)\) as the coordinatewise sum of \(M_t(G)\). It prints \(S(G)=\sum_{t=1}^{|V(G)|}S_t(G)\). Ordinary reconstructability distinguishes nonisomorphic labelings using \(M(G)\). The printed sum-reconstructability definition uses \(S(G)\).
- Theorem 21, statement on p. 11 and first order query on p. 12. Its graph is \(S_{1,1,m}\) for \(m\ge 0\). Its proof accesses separate queries \(S_t\), starting with the degree-weighted \(S_2\) equation and the earlier leaf and center queries.
- Section 6, p. 28. The authors ask “is any other subdivided star \(S_{1,k,\ell}\) with \(k>1\) (sum)-reconstructable when \(\ell\) can be large?”

## Source correspondence

For fixed underlying graph \(S_{1,4,20m+7}\), the independent formal results give injectivity of the whole family of \(S_t\) for every natural \(m\) and any symbol type. For a finite alphabet, \(M(G)\) recovers each \(S_t\) because summing a composition's symbol counts determines the subgraph order. This gives ordinary reconstruction for \(k=4\) and arbitrarily large \(\ell\) in §6.

For \(m\ge1\), two nonisomorphic binary labelings of the same spider agree under the single printed sum \(S(G)\). The labels differ only in the position of the unique \(A\) on the long arm. These witnesses concern the \(k=4\) family. Theorem 21's family and the remaining choices of \(k,\ell\) lie outside this result.

The citation supplies definitions and the research question. The formal graph construction, incidence identities, and proofs are independent of the paper's proofs. Publication priority for the \(k=4\) results remains unverified.
