---
bibkey: wang2026deferredquantummemory
authors: Maida Wang, Xiao Xue, Minh Chung, Tobias Guggemos, and Peter V. Coveney
year: 2026
title: Quantum Memory beyond Classical Bounds for Long-Context Language Models
doi: 10.48550/arXiv.2612.16703
url: https://arxiv.org/abs/2612.16703v1
claim: Section III.2 leaves the uniform deferred-query classical bound at 256 labels conditional on a 255-edge Ising extremum.
strata_touched:
  - D5/S3/Quantum/EnvironmentRecords
license: citation-only
triage: anchor
---

## Verified locator

Sections III.1–III.2 and Eq. (2) of arXiv:2612.16703v1. The encoder
sees 256 independent fair bits and the decoder later receives a
uniform nonzero XOR query, independent of those bits. The answer
names an eligible pair and reports its parity. The classical limit
uses 255 graph edges, one from each nonzero XOR class.
[Primary source](https://arxiv.org/html/2612.16703v1#S3)

## Closed finite case

At inverse temperature $\lambda=\log(53/50)$, a 23-clique with one
additional vertex joined to two clique vertices maximizes the normalized
zero-field ferromagnetic Ising partition function among simple graphs with
255 edges. Isolated vertices are allowed. Kelmans compression gives a
threshold graph. Averaging over its independent vertices makes the partition
function convex in the multiplicities of their clique neighborhood sizes.
This bounds each candidate by one of 351 upper sums or two exact cases
with clique size 23. Rational arithmetic certifies
$(256Z_{\max})^{100}<(53/50)^{12801}$.

Equation (2) gives mean classical success strictly below $0.751$ for an
eight-bit record or a record with at most eight bits of mutual information
with the input. The graph extremum holds at the stated temperature and the
success bound applies to the protocol with its XOR label constraints.
[Proof, certificate and Lean targets](https://github.com/the-omega-institute/trureturing-requests/issues/1973)

An XOR-realizable graph cannot have a 23-clique. Its 253 distinct pair
masks would XOR to zero, but the two nonzero missing masks have a
nonzero XOR. The first compression step that creates a 23-clique has a
strict positive contribution from a triangle in the new clique. A lower
bound on this increment and rational logarithm estimates sharpen the
success bound to strictly below $0.750551$.
[XOR-specific proof](https://github.com/the-omega-institute/trureturing-requests/issues/1973#issuecomment-7612213194)

For any mean success $p$, Eq. (2) in its mutual information form gives
$I(X;M)\ge 255\lambda(2p-1)-\log Z$ in nats for the input $X$ and classical
record $M$, where $Z$ is the certified partition-function upper bound. A
degenerate register reset isothermally without retained side information
has an average work cost of at least $k_B T$ times the positive part of that
quantity. This last inference uses $H(M)\ge I(X;M)$ and the same reset model
as the record-entropy bound in EnvironmentRecords.
