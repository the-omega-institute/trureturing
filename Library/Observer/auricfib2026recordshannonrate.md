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
