---
bibkey: kishikainakashimainenagabannai2025nyldon
authors: Kaisei Kishi; Kazuki Kai; Yuto Nakashima; Shunsuke Inenaga; Hideo Bannai
year: 2025
title: "Nyldon Factorization of Thue-Morse Words and Fibonacci Words"
doi: 10.48550/arXiv.2507.23659
url: https://arxiv.org/html/2507.23659v2
claim: "Section 5 constructs an explicit infinite nondecreasing sequence of finite Nyldon words whose concatenation is the infinite Thue–Morse word."
strata_touched:
  - D5/S1/Words/Nyldon/InfiniteUniqueness
license: citation-only
triage: anchor
---

# Nyldon Factorization of Thue-Morse Words and Fibonacci Words

For the ordered alphabet \(a<b\), the paper defines
\(\mathrm{TM}_0=a\) and
\(\mathrm{TM}_{k+1}=\mathrm{TM}_{k}\overline{\mathrm{TM}_{k}}\), where an
overbar swaps the letters. Its infinite Thue–Morse word is the limit of
these prefixes. Section 5 gives a factorization into an infinite sequence
of finite Nyldon words.

## Verified locator

https://arxiv.org/html/2507.23659v2
https://doi.org/10.48550/arXiv.2507.23659

Section 1 says the authors have yet to show uniqueness of their type-(1)
factorization. In Fleischmann, Huch and Nowotka (2023), Theorem 3.1
(p. 27), class II is the same form and is already covered by uniqueness.
[Fleischmann–Huch–Nowotka literature note](fleischmannhuchnowotka2023infinitenyldon.md)

Section 2, “Thue-Morse Words,” defines the finite prefixes and their limit.
Section 5, Definition 1, gives \(w_1=a,w_2=b,w_3=ba,w_4=baabbaa\) and, for \(n\ge5\),

\[
w_n=b\,\mathrm{TM}_{2n-8}\,\overline{\mathrm{TM}_{2n-6}}\,
     \overline{\mathrm{TM}'_{2n-6}},
\]

where the prime deletes the last letter. Theorem 3 establishes prefix
coverage, adjacent lexicographic nondecrease, and Nyldon membership,
respectively via Lemmas 5, 6 and 9.
[Definition 1](https://arxiv.org/html/2507.23659v2#Thmdefinition1) ·
[Theorem 3](https://arxiv.org/html/2507.23659v2#Thmtheorem3)
