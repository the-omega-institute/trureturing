---
bibkey: chardine2026highaltitude
authors: Clément Chardine
year: 2026
title: "Recamán's sequence at high altitude"
doi: 10.48550/arXiv.2612.03291
url: https://arxiv.org/abs/2612.03291v1
claim: Definition 3.1 defines the half-open relative-area witness. Section 7 defines W and D over arbitrary walks. Section 9, Problem 9.2 asks for a constant c less than 2 in the uniform bound W ≤ cD.
strata_touched:
  - D5/S3/Combinatorics/Games/ChardineThreeHalves
license: CC-BY-4.0
triage: anchor
---

# Recamán's sequence at high altitude

## Verified locator

The version used here is arXiv:2612.03291v1 (DOI 10.48550/arXiv.2612.03291).
Definition 3.1, Sections 7 and 9, and Problem 9.2 are in the versioned
article. [arXiv v1](https://arxiv.org/abs/2612.03291v1)

## Definitions and bound

Definition 3.1, Section 3, printed page 4 of https://arxiv.org/pdf/2612.03291v1
requires an earlier time s with target height one greater than source height
and relative area −1 over the half-open interval from s to t. Section 7,
printed pages 10–11, drops the play rule and counts witnessed up-steps and
all down-steps in the first N steps of an arbitrary walk. Proposition 7.2
proves the factor-two bound by two kinds of charges. Problem 9.2, Section 9,
asks for any uniform constant less than two.

The Apache-2.0 reference implementation at commit
`a4ead171af5be0f5cc199d4d7eadb16b3afcb75f` defines `Wit` in
`lean/Recaman/Game.lean` and `Walk`, `W`, `D` and `Dial` in
`lean/Recaman/Dial.lean`.

- [Game.lean](https://github.com/eyusd/recaman-growth/blob/a4ead171af5be0f5cc199d4d7eadb16b3afcb75f/lean/Recaman/Game.lean)
- [Dial.lean](https://github.com/eyusd/recaman-growth/blob/a4ead171af5be0f5cc199d4d7eadb16b3afcb75f/lean/Recaman/Dial.lean)
- [Upstream license](https://github.com/eyusd/recaman-growth/blob/a4ead171af5be0f5cc199d4d7eadb16b3afcb75f/LICENSE)
