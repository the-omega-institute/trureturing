---
bibkey: davissimay2020further
authors: Robert Davis and Greg Simay
year: 2020
title: Further Combinatorics and Applications of Two-Toned Tilings
doi: 10.1080/00150517.2020.12427572
url: https://arxiv.org/abs/2001.11089v1
claim: "Conjecture 3.44 counts exact maximal run occurrences in compositions. Section 3.6 requests a combinatorial proof of a Pell tiling sum whose printed index is one too small."
strata_touched:
  - D5/S1/Words/Compositions/ConstantBlocksDistinctRunSums
  - D5/S1/Recurrence/PellCompanionGcd
license: citation-only
triage: anchor
---

# Davis and Simay on two-toned tilings

## Verified locator

Robert Davis and Greg Simay, *Further Combinatorics and Applications of Two-Toned Tilings*, *The Fibonacci Quarterly* **58**(4), 300–320 (2020), DOI 10.1080/00150517.2020.12427572. Definitions 1.1 and 2.1 give the unconstrained and terminal-white tiling counts. Proposition 3.40 is on p. 316. Conjecture 3.44, the combinatorial-proof invitation and Proposition 3.45 are on p. 317, with the generating-function proof on p. 318. In arXiv v1, Proposition 3.40 is on p. 15 and the two targets are on p. 16. The editions agree on the terminal-tile requirement and contain both Pell print errors described below. [DOI](https://doi.org/10.1080/00150517.2020.12427572) · [Journal PDF](https://www.fq.math.ca/Papers/58-4/davissimay01292020rev.pdf) · [arXiv v1](https://arxiv.org/abs/2001.11089v1)

## Conjecture 3.44

The count includes each maximal block of exactly $\ell$ copies of a positive part $k$, over all compositions of $n$. The one-red count uses its white-cell weight, and Proposition 3.40 sets negative weights to zero. [Marked-run proof](../../Problems/davis-simay-2020-maximal-composition-runs.md)

- Gregory L. Simay's 20 February 2018 A034007 comment states the exact second difference as Conjecture 2 and gives a worked example. Its A045623 counts occurrences of a unit part in a composition of weight $m+1$, equivalent to the one-red count $a(1,m)$ by coloring the marked unit red. For $k=1$, Christian G. Bower's 23 January 2004 A034007 interpretation counts ordered pairs of possibly empty compositions neither of which starts with $1$. Reverse the left gap in the marked split to obtain $R(n+\ell,1,\ell)=\mathrm{A034007}(n)$ for $n\ge0$. Simay's 18 February note displays $n+\ell-1$ for the composition weight, while the tabulated examples $4$ and $44$ appear at residual weights $3$ and $6$. [A034007 comments](https://oeis.org/A034007/internal) · [Indexed values](https://oeis.org/A034007/b034007.txt) · [A045623](https://oeis.org/A045623)
- Ayla Gafni's 2009 §1 gives the multivariate Smirnov-word series $(1-\sum_{j\ge1}y_j/(1+y_j))^{-1}$ in its finite-alphabet version and expands each letter to a maximal block. Substitute $y_j=x^j/(1-x^j)$ and add $u x^{k\ell}$ to $y_k$. The coefficient of $u$ selects one run and is $x^{k\ell}(1-x^k)^2T(x)^2$, where $T(x)=(1-x)/(1-2x)$ counts compositions including the empty one. Coefficient extraction is valid with a finite alphabet through each desired weight. The coefficients of $T(x)^2$ count ordered white gaps, giving the exact second difference. Gafni's Proposition 1 and Herbert Wilf's Theorem 3 address bounded longest runs. [Gafni](https://arxiv.org/pdf/0907.5553) · [Wilf](https://arxiv.org/pdf/0906.5196)
- Edward A. Bender and Zhicheng Gao, §4, Proposition 1 and Example 5, give a weight-preserving compression of maximal runs of an unbordered subcomposition into new part symbols. The singleton subcomposition $(k)$ supplies a structural antecedent. Davis and Simay's Proposition 3.40 gives the all-length count, which yields the exact count by compressing a marked run to count a length threshold and subtracting consecutive thresholds. [Bender–Gao](https://arxiv.org/pdf/1605.04353) · [Davis–Simay, Proposition 3.40](https://arxiv.org/pdf/2001.11089v1#page=15)
- Igor Kleiner's Theorem 4.1 gives the initial-run count $c_{t-k\ell}-c_{t-k(\ell+1)}$, where $c_j$ counts compositions including $c_0=1$ and is zero at negative indices. Taking $t=p+k\ell$ gives $c_p-c_{p-k}$ for an eligible right gap of weight $p$. Reverse the left gap and convolve two such counts to recover the all-position second difference. Bevan and Threlfall §4.1.1 treats equal positive consecutive patterns in weak compositions, where a counted pattern can be a subblock of a longer run. [Kleiner](https://arxiv.org/pdf/2609.30314v1) · [Bevan–Threlfall](https://arxiv.org/pdf/2309.06287v2)

The exact formula was stated in 2018 and follows by specialization from earlier published machinery. The inspected sources did not present the all-position second difference as a proved theorem.

## Proposition 3.45 and the combinatorial invitation

The paper normalizes $P(0)=0$ and $P(1)=1$. Its displayed generating function $1/(1-2x-x^2)$ gives $P(n+1)$ at degree $n$. The printed $P(n)$ already fails at $n=0$. The $i$-th summand requires exactly $2i+1$ red unit tiles on $n+1$ cells and a suffix of $2i$ positive-length white tiles. It vanishes for $4i>n$. [Bijection and counterexample](../../Problems/davis-simay-2020-pell-tiling-bijection.md)

Put $u=(1-x)/(1-2x)$. The $2i+2$ white composition gaps and the $2i$ terminal excess lengths contribute $x^{4i}u^{2i+2}(1-x)^{-2i}$. Summing gives $u^2\sum_{i\ge0}(ux^2/(1-x))^{2i}=1/(1-2x-x^2)$, whose degree-$n$ coefficient is $P(n+1)$. The printed inner power in $u^2\sum_{i\ge0}(ux^{2i}/(1-x))^{2i}$ gives $x^{4i^2}$ in place of $x^{4i}$. With the printed power, the coefficient of $x^8$ is 984 instead of 985. [Journal, p. 318](https://www.fq.math.ca/Papers/58-4/davissimay01292020rev.pdf#page=19) · [Preprint, p. 16](https://arxiv.org/pdf/2001.11089v1#page=16)

- Simay's 25 May 2018 A000129 comment gives the exact shifted formula via iterated partial sums and discards the initial zero. Identities 6 and 8 of Benjamin, Chinn, Scott and Simay (2011) give the connection from iterated partial sums to the constrained tilings and count those tilings. Their Identity 2 uses a square-and-domino bijection in a Fibonacci model. The 2020 paper’s generating-function method yields the shifted numerical identity after both print corrections. [OEIS A000129](https://oeis.org/A000129/internal) · [Benjamin–Chinn–Scott–Simay](https://www.fq.math.ca/Papers1/49-4/BenjaminChinnScottSimay.pdf) · [Davis–Simay, p. 318](https://www.fq.math.ca/Papers/58-4/davissimay01292020rev.pdf#page=19)
- Benjamin, Plott and Sellers (2008) and Briggs, Little and Sellers (online 2010) use the classical two-color square and one-color domino model for related Pell identities. Henri Mühle's §2.2 and Proposition 3.3 give a bijection for unrestricted two-toned tilings and $(m,n)$-words. The source of that bijection has no terminal-white requirement. Carolina Melo's Proposition 45 obtains Pell counts from matchings or routes in a different class of boards. [Benjamin–Plott–Sellers](https://doi.org/10.1007/s00026-008-0350-5) · [Briggs–Little–Sellers](https://doi.org/10.1007/s00026-011-0067-8) · [Mühle](https://arxiv.org/pdf/2510.00226) · [Melo](https://arxiv.org/pdf/2410.23458v2)

The inspected works yielded no combinatorial proof of this exact constrained sum. Priority remains unverified. Coverage of the 2008 paper is limited to the abstract and the later authors' description. Rate limits constrained the citing-work search.

## Source use

The dossiers independently state the definitions and results and credit the sources of the mathematical facts. The journal copy has no identified reuse grant. The arXiv license permits distribution by arXiv, and the OEIS end-user agreement identifies CC BY-SA 4.0. [arXiv record](https://arxiv.org/abs/2001.11089v1) · [Crossref record](https://api.crossref.org/works/10.1080/00150517.2020.12427572) · [OEIS end-user agreement](https://oeis.org/wiki/The_OEIS_End-User_License_Agreement)
