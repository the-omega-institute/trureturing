---
bibkey: trureturing2026stablecategorysubdivisioncarriers
authors: Trureturing contributors
year: 2026
title: Terminal contraction of accelerated subdivision carriers
doi: null
url: https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026stablecategorysubdivisioncarriers.md
claim: In the four-for-three ordinary subdivision recurrence, sufficiently late selector carriers contract after a simplicial map with nullhomotopic realization.
strata_touched:
  - D5/S3/Topology/StableCategory/SubdivisionCarriers/SelectorCarrierNormalForm
license: citation-only
triage: anchor
---

<!-- GID: D5/L/Topology/trureturing2026stablecategorysubdivisioncarriers -->

# Terminal contraction of accelerated subdivision carriers

## Verified locator

The normal form and its terminal contraction are proved in the
Lean module linked below. The open question guiding the construction
is Question 6.3 of the original paper.
[Repository note](https://github.com/the-omega-institute/trureturing/blob/dev/Library/Topology/trureturing2026stablecategorysubdivisioncarriers.md)

Let \(A\) and \(K\) be finite complexes and let \(g:A\to K\) be
simplicial with nullhomotopic realization. In each round subdivide the parameter four
times and the comparison target three times. Construct the comparison
\(\operatorname{sd}^{4m} A\to\operatorname{sd}^{3m} A\) by composing the
third subdivision of the previous comparison with a face-member selector
for the additional source step. The selector can vary at every round.

The Lean normal form joins this comparison by contiguity to the
\(3m\)-fold subdivision of an ordinary composition of \(m\) face-member
selectors. For one step, the map sending a flag to its greatest face
lies in the same contiguity class as a selector on that flag and as the
subdivision of the preceding selector. The higher-round comparison
lifts and composes those chains. Once \(m\) reaches the source depth
required by simplicial approximation of the fixed-target nullhomotopy,
the composite with \(\operatorname{sd}^{3m}g\) contracts in
\(\operatorname{sd}^{3m}K\). The same terminal vertex works at all later
rounds, by retaining it under subdivision.

The theorem is independent of the dimension of \(A\). For Question 6.3
in dimension four, this permits a two-dimensional parameter at the
terminal stage. Constructing a refinement that maintains the other
colour while accelerating that parameter remains open.

The theorems `accelerated_carrier_normal_form` and
`eventually_contracts_accelerated_carrier` are in
`D5.S3.Topology.StableCategory.SubdivisionCarriers.SelectorCarrierNormalForm`.
[Question 6.3](https://arxiv.org/html/2609.39615v1#S6.Thmtheorem3) · [Source note](mosqueraloistanaka2026stablecategory.md)
