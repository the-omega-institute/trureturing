---
bibkey: "gregorattiwerner2003quantumlostfound"
authors: "Matteo Gregoratti and Reinhard F. Werner"
year: 2003
title: "Quantum Lost and Found"
doi: null
url: "https://arxiv.org/abs/quant-ph/0209025"
claim: "Proposition 8 bounds corrected entanglement fidelity for a fixed Kraus record by the sum of squared trace norms of the Kraus operators, divided by the square of the input dimension."
strata_touched:
  - D5/S3/Quantum/EnvironmentRecords
license: "citation-only"
triage: "anchor"
---

# Recovery conditioned on an environment record

Section V, Proposition 8 obtains the optimal correction for a fixed environmental Kraus record by polar decomposition, with the bound in terms of squared Kraus trace norms. For a diagonal Kraus operator the polar correction cancels the diagonal phases. [Primary source](https://arxiv.org/html/quant-ph/0209025#S5)

## Repeated tetrahedral labels

A four-level system writes the same label into \(n\) tetrahedral environment qubits. Let \(F_{\mathrm{sep}}(n)\) denote the maximum corrected entanglement fidelity on the maximally mixed system input over complete separable measurements of the environment and arbitrary outcome-dependent recovery. Rank-one product refinement and Proposition 8 reduce its excess over \(3/4\) to a four-likelihood objective.

Put \(\kappa=(16/27)^{1/4}\) and \(c=3(\log 3)^2/[8(2-\log 3)^2]\). The project continuation proves
\[
\limsup_{n\to\infty}\frac{4(F_{\mathrm{sep}}(n)-3/4)}{\kappa^n}
\leq (1+2c/3)^{-3/2}=0.6226851494\ldots .
\]
The proof links terminal likelihood balance to a quadratic penalty for the sum of the local Bloch vectors. A Gaussian average of collective Pauli unitaries supplies a positive test for POVM completeness. Its product-state expectation has limiting covariance \(2I/3\) on the outcomes retained in the bound, and its normalized trace has limiting covariance \(I\). The proof controls the coefficient at the stated upper base. The optimal base and the optimal coefficient remain open. [Proof and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1559#issuecomment-7458174925)
