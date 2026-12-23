---
bibkey: beatonbritt2026poweredcatalan
authors: Nicholas Beaton, Nathan Britt
year: 2026
title: "23-1-4 avoiding permutations and the powered Catalan numbers"
doi: 10.48550/arXiv.2612.16039
url: https://arxiv.org/pdf/2612.16039v1
claim: "Conjecture 6.1(1) asks whether 2-14-3, 2-41-3, 14-2-3, and 3-2-14 are Wilf-equivalent. Conjecture 6.1(2) asks the same for 13-24 and 24-13."
strata_touched:
  - D5/S3/Combinatorics/Permutation/BeatonBrittWilfEquivalence
  - D5/S3/Combinatorics/Permutation/SemiBaxter/Equinumerosity
  - D5/S3/Combinatorics/Permutation/LinFu/Bijection
license: citation-only
triage: anchor
---

# Beaton and Britt, 23-1-4 avoiding permutations and the powered Catalan numbers

## Verified locator

- DOI `10.48550/arXiv.2612.16039` and [arXiv:2612.16039v1](https://arxiv.org/pdf/2612.16039v1).
- Section 1, p. 1, defines vincular containment by requiring adjacency where there is no dash.
  It defines Wilf equivalence as equality of avoidance counts at every size.
- Section 1.2, p. 3, and Table 1, p. 4, report two known pairs, `2-14-3 ≡ 2-41-3`
  and `14-2-3 ≡ 3-2-14`. They identify the cross-pair comparison as the outstanding
  step in part (1). Table 1 also shows the counts of `13-24` and `24-13` agreeing
  through size eight. [Known pairs](https://arxiv.org/pdf/2612.16039v1#page=3) ·
  [Table 1](https://arxiv.org/pdf/2612.16039v1#page=4)
- Section 6.2, p. 18, states Conjecture 6.1(1), which asks for
  `2-14-3 ≡ 2-41-3 ≡ 14-2-3 ≡ 3-2-14`. [Conjecture 6.1(1)](https://arxiv.org/pdf/2612.16039v1#page=18)
- Section 6.2, p. 18, states Conjecture 6.1(2), “The following two vincular patterns are
  Wilf-equivalent: 13-24 ≡ 24-13.” [Conjecture 6.1(2)](https://arxiv.org/pdf/2612.16039v1#page=18)

## Reading of the statement

In part (1), the cross-pair comparison can be stated as equality of the
`14-2-3` and `2-14-3` avoidance counts at every size, the exact statement of
Baxter–Shattuck Conjecture 22(2). The two known pairwise equivalences extend
that comparison to all four patterns. [Baxter–Shattuck Conjecture 22(2)](https://arxiv.org/pdf/1309.7111v2#page=19)

In part (2), an occurrence of either pattern has positions `i, i+1, j, j+1`,
with `i+1 < j`. The
four values have relative ranks `1, 3, 2, 4` for `13-24` and `2, 4, 1, 3` for `24-13`.
The conjecture asks for equality of the two counts for every size.


## Lin–Fu’s joint distribution

Beaton and Britt restate Lin and Fu’s Conjecture 4.2 as Conjecture 1.4,
p. 3 of arXiv:2612.16039v2. For every order, it compares the ordered quadruple
of permutation right minima, left minima, right maxima and adjacent ascents
on the 23-1-4 avoiders with the ordered quadruple of zeros, maximal sites,
right minima and repeated positions on 110-avoiding inversion sequences.
A maximal site has value one less than its one-based index. A repeated
position has a value already seen at an earlier position.
[Conjecture 1.4](https://arxiv.org/pdf/2612.16039v2#page=3) ·
[Lin and Fu, §4, Conjecture 4.2](https://arxiv.org/html/2003.11813v1#S4.Thmtheorem2)

Beaton and Britt’s Theorem 1.6 proves the joint projection to three
coordinates. It leaves out permutation right maxima and sequence right
minima. Their §2 describes the Callan tree and inversion-sequence growth
rules. Theorem 2.1 matches the five statistics listed there.
[Theorem 1.6](https://arxiv.org/pdf/2612.16039v2#page=3) ·
[Theorem 2.1](https://arxiv.org/pdf/2612.16039v2#page=7)
