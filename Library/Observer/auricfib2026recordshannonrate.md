---
bibkey: auricfib2026recordshannonrate
authors: The Omega Institute
year: 2026
title: AURIC FIB 环境实测记录的 Shannon 熵率
doi: null
url: https://api.github.com/repos/the-omega-institute/trureturing-source-theories/git/blobs/9a9a0846680dd2fa84c73a2f50ec665d5cdd2674
claim: "The source defines the fair measured class law used in finite-horizon Shannon entropy."
strata_touched:
  - D5/S3/Quantum/Measurement/Auric/FairProjectiveRecord
license: citation-only
triage: anchor
---

## Verified locator

Section 2, equations (2.1)–(2.3), supplies the fair class law and defines its Shannon entropy. The finite law sums one copy of the fair word mass for each word in the physical record fiber. [Pinned source](https://api.github.com/repos/the-omega-institute/trureturing-source-theories/git/blobs/9a9a0846680dd2fa84c73a2f50ec665d5cdd2674)

## Conditional entropy in an exact phase simulator

For exact deterministic phase simulators, the joint classical record and retained Choi output have pure conditional branches. Their conditional entropy equals the record Shannon entropy minus the quantum output entropy. The spectral criterion yields a positive per-block lower bound even with correlated labels across blocks. The AURIC theorem above gives the Shannon weights for a specified measured record. The simulator result optimizes over allowed exact records of a fixed phase process. In an isothermal average-work reset of a degenerate memory, preserving the Choi marginal and its Hamiltonian with vanishing endpoint interaction energy gives a lower bound of k_B T times the conditional entropy in nats. [Conditional erasure](../Entropy/delrio2011thermodynamic.md) · [Exact phase record proof](../../Blueprint/D5/S3/Quantum/EnvironmentRecords.md#entropy-rate-of-exact-deterministic-phase-records)

A fixed faithful qubit reset gives another exact comparison of record
implementations. The same observed outcomes arise from a persistent
branch choice and from independent choices at each link. With records
of those choices and only the observed outcomes as erasure side
information, their conditional entropy difference is (n−1)H(K).
At the sharp hidden-memory rate, the four-label optimizer minimizes
H(K). [Fixed-reset rate and record assumptions](kaur2026fixedresets.md#faithful-qubit-reset)

For the five-level graph Schur channel of a three-vertex path,
perfect environment-assisted correction on N blocks forces a
uniform merged law of 4^N records. The lower bound allows a
collective environment measurement and conditional system
correction. With the uncorrected Choi output and its reference
available as side information, the minimum conditional record
entropy per copy is log 4 minus the entropy of (1/2, 3/10, 1/5).
If the side information instead consists of the perfectly
corrected Choi state, the conditional record entropy is the
full log 4 per copy. The isothermal reset interpretation
requires the matching side register and endpoint conditions.
[Graph phase factorization and reset budget](https://github.com/the-omega-institute/trureturing-requests/issues/1779)

For a connected bipartite graph with five vertices, one copy
requires eight records and three bits of entropy. A collective
record on three copies uses exactly 256 equiprobable outcomes.
The three-block alphabet bound is sharp and this construction
saves one bit of Shannon entropy relative to independent optimal
one-copy records. The same saving holds for conditional entropy
with the uncorrected Choi state as side information because both
choices implement the same channel. [Three-block result](https://github.com/the-omega-institute/trureturing-requests/issues/1779#issuecomment-7491519598)

## Exact restoration record rates for additive noise and erasure

For finite group additive noise on ℓ≥2 letters, let q be the erasure probability and w_g the probabilities of x↦xg, with q+Σ_g w_g=1. Allow finite collective measurements of the pure Stinespring environment and conditional CPTP recovery equal to the identity on the full block input. Entropies are in bits on maximally mixed input. For 0<q<1/ℓ, the exact resolved rate with one Kraus operator per report is log₂ ℓ+H(q,(w_g)_g). Grouped correctable reports have rate (1+q)log₂ ℓ+(1−q)H((w_g/(1−q))_g). Resolved total excess tends to zero and grouped upper overhead is log₂(n+1)+o(1). At the five-dimensional maximizer these rates are 2.451143571959 and 1.949028664432 bits. The effective qubit-to-qutrit channel has rows (a,b,q),(b,a,q), with its output multiplicity discarded before dilation. Recovery requires the quantum qutrit before irreversible classical readout.

At q=1/ℓ, with the finite collective environment measurements and conditional recovery on the retained quantum system described above, every correcting isometry contains the all-erasure vector in its range, since the averaged projection entry there is (ℓq)^n=1. Orthogonal-range grouping is impossible and the grouped and resolved minima agree at every block length. With H₀=H(q,(w_g)_g), the full shared rate is log₂ ℓ+H₀ for every retained-noise law. For H(q,(w_g)_g)<log₂ ℓ, coherent isometries on disjoint subcubes cover sparse columns, local list edge-coloring fills the other inputs, and residual injections give exact finite-block correction. The construction achieves entropy n(log₂ ℓ+H(q,(w_g)_g))+O(log n) in this regime. Keeping ν_g=w_g/(1−q) fixed, the grouped rate jumps upward by −(1−1/ℓ)log₂(1−1/ℓ) at q=1/ℓ relative to its limit from below. For binary noise with retained-law entropy h, the critical rate is 2+h/2 and the limit from below is 3/2+h/2, a half-bit jump. For q>1/ℓ the projection bound excludes exact restoration. [Full critical-rate proof](https://github.com/the-omega-institute/trureturing-requests/issues/1785#issuecomment-7508745346)

For uncorrected reference–output side information A, H(K|A)=H(K)+Σ_k p_k S(J_k)−nS(J), where J and J_k are normalized Choi states. The conditional states are pure for resolved reports. Both constructed strict-region protocols have H(K|A)→0. With only the corrected reference–logical pair retained, H(K|side)=H(K). A separate isothermal average-work reset of degenerate memory, preserving the side marginal and Hamiltonian with vanishing endpoint interactions, gives W_reset≥k_B T ln(2)H(K|side). Interpreting this as heat also requires zero memory-energy change and an energy balance. The independently audited binary and critical paper proofs and the finite-group extension supply the [restoration theorem](../../Blueprint/D5/S3/Quantum/EnvironmentRecords.md#exact-restoration-record-rates-for-additive-noise-and-erasure). [Proofs and Lean targets](https://github.com/the-omega-institute/trureturing-requests/issues/1785#issuecomment-7507889517)
