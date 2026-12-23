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
The proof links terminal likelihood balance to a quadratic penalty for the sum of the local Bloch vectors. A Gaussian average of collective Pauli unitaries supplies a positive test for POVM completeness. Its product-state expectation has limiting covariance \(2I/3\) on the outcomes retained in the bound, and its normalized trace has limiting covariance \(I\). The proof controls the coefficient at the stated upper base. The construction below determines the optimal base. The optimal coefficient remains open. [Proof and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1559#issuecomment-7458174925)

## Sharp exponential rate and finite measurements

The limiting \\(n\\)th root of \\(F_{\mathrm{sep}}(n)-3/4\\) is \\(\kappa\\). For all sufficiently large \\(n\\), the fixed-padding construction gives a lower bound \\(C\kappa^n n^{-3/2}\\) with \\(C>0\\). Two positive boundary identities and a balanced falling-factorial estimate certify the polynomial decomposition. The four-likelihood converse gives a matching exponential upper bound for every separable POVM. [Full construction and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1559#issuecomment-7458451045)

The same exponent is attainable with at most 29 final outcomes for all sufficiently large lengths. Group uniform-triple effects by excluded label and relative phase, use a conditional tilted measurement on the perfect branch, and combine all dark effects. Five classical bits suffice for the reported outcome. Quantifying implementation memory and heat requires a physical realization of the measurement. [Five-bit construction](https://github.com/the-omega-institute/trureturing-requests/issues/1559#issuecomment-7458451045)

In the projector cone with uniform triples, dark products, and the balanced perfect branch, the eight-copy optimum is \\(1747/2268\\). The matching upper bound uses a vertex coefficient functional on all 48 degree-eight generators. The coefficient \\(G_m\\) of the perfect branch at length \\(4m\\) is at most \\(\binom{4m}{2m}\\), by restriction to two complementary variables and coefficient positivity. The sharp subexponential order and the LOCC optimum remain open. [Eight-copy certificate](https://github.com/the-omega-institute/trureturing-requests/issues/1559#issuecomment-7458278215)
