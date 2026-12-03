---
bibkey: fiuraseksedlak2014processfidelity
authors: Jaromír Fiurášek, Michal Sedlák
year: 2014
title: Bounds on quantum process fidelity from minimum required number of quantum state fidelity measurements
doi: 10.1103/PhysRevA.89.012323
url: https://arxiv.org/abs/1401.5964v1
claim: The two-qubit basis plus superposition fidelity bound is sharp. Section IV asks whether the multi-qubit construction also attains the optimum.
strata_touched: []
license: citation-only
triage: anchor
---

# Exact process fidelity from basis and superposition tests

Sections II–III derive and prove the sharp two-qubit lower bound. Section IV gives a candidate in Eq. (55) and the threshold in Eq. (56), followed by the explicit unresolved optimality question for more than two qubits. The data are the average computational-basis survival fidelity and the survival fidelity of one uniform superposition. [Source and question](https://arxiv.org/html/1401.5964v1#S4)

The basis and superposition fidelities determine an exact minimum process fidelity for every finite dimension at least two. The proof splits the normalized Choi matrix by the uniform input ray. Projecting the trace-zero diagonal subspace into the two sectors gives orthonormal frames and a two-variable norm inequality. A permutation-invariant positive Choi matrix realizes equality and respects the trace-preserving input marginal. Mixtures of phase-shifted cycles give the entire zero-fidelity branch. [Proof and deferred Lean target](https://github.com/the-omega-institute/trureturing-requests/issues/1187)

Mayer and Knill give the general process-fidelity SDP and solve several other input families. Lin and Li compute linear certification constants and ask about exact finite-error envelopes. For the basis plus one uniform ray, the sharp two-fidelity bound gives the entire envelope, including for unequal control weight with a uniform weight on the basis. Romer, Reich and Koch use the same probe family to reconstruct a unitary component from output states. The exact certification bound compares to a specified reference unitary and allows every CPTP channel. [Mayer and Knill](https://arxiv.org/html/1805.04491v1) · [Lin and Li](https://arxiv.org/html/2611.40682v1) · [Romer et al.](https://arxiv.org/html/2507.17648v5)
