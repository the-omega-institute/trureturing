---
bibkey: bergman2026posetproducts
authors: George M. Bergman
year: 2026
title: Some frustrating questions on dimensions of products of posets
doi: 10.1016/j.disc.2026.115002
url: https://arxiv.org/abs/2312.12615v4
claim: Question 4.4 asks whether connected posets satisfying the hypotheses of (4.5) always attain equality in its upper bound.
strata_touched:
  - D5/S3/Combinatorics/Poset/BergmanQuestion44Refutation
license: citation-only
triage: anchor
---

# Dimensions of products of posets

George M. Bergman, *Some frustrating questions on dimensions of products of posets*,
Discrete Mathematics 349(6), June 2026, 115002, DOI
[10.1016/j.disc.2026.115002](https://doi.org/10.1016/j.disc.2026.115002),
arXiv:2312.12615v4.

Section 4 defines absorbency by requiring equality after multiplication by every tuple
of nonempty chains. Equation (4.5) states that if `dim(Q) >= abs(P)` and
`dim(P) >= abs(Q)`, then

```text
max(dim(P), dim(Q)) <= dim(P x Q)
  <= dim(P) + dim(Q) - max(abs(P), abs(Q)).
```

Question 4.4 asks:

> If the posets P and Q in (4.5) are connected, must equality hold in the final inequality of the conclusion thereof ?

The printed v4 source, v1 source, and the author’s final preprint preserve this wording.
The author’s later *Further thoughts on dimensions of posets*, arXiv:2607.13385v1,
contains a differently numbered Question 4.2 about all-partner product dimensions.
It does not state Question 4.4 or its finite witness.

Bergman cites Trotter for `dim(S_d x S_d) = 2d - 2` for `d >= 3` and Reuter’s
Theorem 13 for the nonexistence of a dimension-three poset `P` with
`dim(P x P) = 3`. Those cited results are context for the absorbency discussion.
They do not settle the connected-pair equality question.

The DOI landing record and arXiv v4 were read from the private source capture used for
this dossier. The captured v4 PDF SHA-256 is
`9a95fccd4392073e11feb27ebe37c748cb9c66f59b2f7b56efcbb48af16ddd25`.
This note records source and literature scope. It makes no priority claim.

## Verified locator

- URL: https://arxiv.org/abs/2312.12615v4
- DOI: 10.1016/j.disc.2026.115002
- Version: v4; Discrete Mathematics 349(6), 2026, article 115002.
- Source locator: Definition 1.1, Definition 4.1, Lemma 4.2 equation (4.5), Question 4.4, printed page 9.
- Source capture SHA256: `9a95fccd4392073e11feb27ebe37c748cb9c66f59b2f7b56efcbb48af16ddd25`.
