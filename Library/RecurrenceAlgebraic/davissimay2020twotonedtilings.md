---
bibkey: davissimay2020twotonedtilings
authors: Robert Davis and Gregory L. Simay
year: 2020
title: "Further Combinatorics and Applications of Two-Toned Tilings (arXiv v1)"
doi: null
url: https://arxiv.org/abs/2001.11089v1
claim: "Conjecture 3.44 counts occurrences of maximal runs of a fixed length. Proposition 3.45 asks for a combinatorial proof of the Pell tiling sum and prints the Pell index one too low."
strata_touched:
  - D5/S3/Combinatorics/TwoTonedTilings/Carrier
  - D5/S3/Combinatorics/TwoTonedTilings/Runs
  - D5/S3/Combinatorics/TwoTonedTilings/Pell
license: citation-only
triage: anchor
---

# Davis and Simay on two-toned tilings

## Verified locator

- The journal article appears in *The Fibonacci Quarterly* 58(4), pp. 300–320. Definitions 1.1 and 2.1 specify the tilings and the terminal white tiles. Proposition 3.40 is on p. 316. Conjecture 3.44 and Proposition 3.45 are on p. 317. The generating-function proof of Proposition 3.45 continues on p. 318. [Journal PDF](https://www.fq.math.ca/Papers/58-4/davissimay01292020rev.pdf) · [DOI](https://doi.org/10.1080/00150517.2020.12427572)
- The same numbered definitions and statements occur in arXiv v1. Sections 3.5 and 3.6 give the run conjecture and Pell proposition. [arXiv v1 record](https://arxiv.org/abs/2001.11089v1) · [arXiv PDF](https://arxiv.org/pdf/2001.11089v1) · [arXiv DOI](https://doi.org/10.48550/arXiv.2001.11089)

## Maximal runs

Conjecture 3.44 counts marked occurrences, with each position counted separately even when one composition contributes several maximal runs. For positive part size and run length, a marked block splits a composition into two ordered gaps. The total size of the gaps is the white length of a one-red-square tiling. Testing the adjacent part in each gap gives the second difference by inclusion–exclusion. Negative white lengths have count zero and the one-red-square board has white length zero.

Simay gave the general formula as *Conjecture 2* in the 20 February 2018 comment on A034007. Bower’s 23 January 2004 comment gives the gap interpretation when the fixed part is one. The general formula also follows by marking one run in Gafni’s §1 multivariate Smirnov-word generating function, or by taking the difference of two length thresholds using Davis and Simay’s Proposition 3.40. Bender and Gao’s §4, Proposition 1 and Example 5 give the related run-to-part construction. [A034007](https://oeis.org/A034007/internal) · [Gafni](https://arxiv.org/pdf/0907.5553) · [Bender and Gao](https://arxiv.org/pdf/1605.04353)

## The Pell index and the bijection

In a summand indexed by (i), a board of length (n+1) contains (2i+1) red unit tiles and ends with (2i) white tiles of arbitrary positive lengths. Feasibility gives (4ile n). Both editions print (P(n)) with (P(0)=0), although the single red square contributes one at (n=0). Their generating function (1/(1-2x-x^2)) already gives the shifted sequence (P(n+1)). Simay recorded the shifted sum in the 25 May 2018 comment on A000129. [A000129](https://oeis.org/A000129/internal)

The bijection uses the multiplicity of dominoes to recover (i), their parity to recover the form of the first two white gaps, and the trailing monomer run of each later block to recover its terminal white tile’s excess length. Benjamin, Chinn, Scott and Simay’s Identities 6 and 8 supply related terminal-white constructions. The inspected literature provided no complete bijection for this constrained sum. The 2008 Pell paper was checked through its abstract and the subsequent authors’ account of its model. [Benjamin et al.](https://www.fq.math.ca/Papers1/49-4/BenjaminChinnScottSimay.pdf) · [Benjamin, Plott and Sellers](https://doi.org/10.1007/s00026-008-0350-5) · [Briggs, Little and Sellers](https://doi.org/10.1007/s00026-011-0067-8)
