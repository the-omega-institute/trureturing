---
bibkey: shankar2026canon
authors: Umesh Shankar
year: 2026
title: Avoiding patterns with three distinct letters in Canon permutations
doi: 10.48550/arXiv.2608.30002
url: https://arxiv.org/abs/2608.30002v2
claim: The ballot coefficient E(r,b) is the stated difference of binomial coefficients; Theorem 7.1 identifies Q with the stated ballot-binomial closed form; Question 9.4 asks for a finite-class generating tree or a fixed classical path or tree model recovering the cut parameters. Conjecture 9.5 asserts that B and Q are Stieltjes moment sequences.
strata_touched:
  - D5/S0/Conventions/IntegerIndexBinomial
  - D5/S0/Certificates/ShankarQStieltjesRefutation
  - D5/S3/Combinatorics/ShankarWords/ShankarQuestion94
license: citation-only
triage: anchor
---

# Avoiding patterns with three distinct letters in Canon permutations

Version 2, sections 2.2, 2.7, 7, and 9 were read. Q counts the lattice
words with k occurrences each of 1, 2, and 3 that avoid the subsequence
321. Theorem 7.1 gives the formula transcribed by `closedFormQ`, with
Q(0)=1 and zero binomial coefficients for negative lower indices.

The coefficient $E(r,b)=\binom{r+b-1}{b-1}-\binom{r+b-1}{b-2}$ is
`D5/S0/Conventions/IntegerIndexBinomial.ballotE`. Its upper index uses
natural subtraction, and its lower indices use integer subtraction with
negative lower binomial indices interpreted as zero.

The Stieltjes refutation concerns the closed-form Q sequence. The separate
path result addresses Question 9.4 by recovering the cut parameters.
Theorem 7.1 supplies the fiber-count formula.

## Verified locator

- DOI: https://doi.org/10.48550/arXiv.2608.30002
- Versioned source: https://arxiv.org/abs/2608.30002v2
- Formula: Theorem 7.1, equations defining E and H immediately before it.
- Target: Conjecture 9.5, both B and Q Stieltjes claims.

- Path question: §9.2, Question 9.4, p. 25.
- Cut statistics: Theorem 7.1, p. 19, including the separate Catalan case.

## Related literature

Anderson et al., §3, Table 1, and OEIS A284733 record unrefined counts of
123-avoiding north-east rectangular-poset extensions. Shankar identifies
the three-row case with Q. Beck and Deligeorgaki, §2, give a binary Dyck
model for the two-row product poset. Laudone's path and tree models treat
other pattern classes, and Question 5.12 concerns the pattern 12ʲ1.
[Anderson et al.](https://arxiv.org/abs/1605.06825) ·
[OEIS A284733](https://oeis.org/A284733) ·
[Beck and Deligeorgaki](https://arxiv.org/abs/2410.03245v3) ·
[Laudone](https://arxiv.org/abs/2608.21351v1)
