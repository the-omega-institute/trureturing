---
bibkey: gopiguruswamiyekhanin2018mrlrc
authors: Gopi, Sivakanth and Guruswami, Venkatesan and Yekhanin, Sergey
year: 2018
title: "Maximally Recoverable LRCs: A field size lower bound and constructions for few heavy parities"
doi: 10.48550/arXiv.1710.10322
url: https://arxiv.org/abs/1710.10322v3
claim: Proposition 3.2 gives a finite-field size lower bound for maximally recoverable local reconstruction codes when the number of global checks is at least two more than the number of local checks per block and at most the number of blocks.
strata_touched:
  - D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ProjectiveIncidenceOverF47
  - D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ThreeBlockRank39Obstruction
  - D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/LinearFieldSizeRefutation
license: citation-only
triage: anchor
---

# A field-size lower bound for maximally recoverable local reconstruction codes

## Verified locator

Definitions 2.1 and 2.2, Proposition 3.2 and equation (6) refer to arXiv:1710.10322v3. The arXiv record identifies SODA 2018 as the conference version. [Version 3 abstract](https://arxiv.org/abs/1710.10322v3) · [DOI 10.48550/arXiv.1710.10322](https://doi.org/10.48550/arXiv.1710.10322) · [Version 3 text](https://arxiv.org/pdf/1710.10322v3)

The journal version is cited as *IEEE Transactions on Information Theory* 66(10), 6066–6083 (2020). The proposition number, equation number and page references below follow arXiv v3.

## Exact finite bound

In the authors' notation $n$ is the code length, $r$ is the group size, $a$ is the number of local checks per group, $h$ is the number of global checks and $q$ is the field size. The dimension is $k=n-(n/r)a-h$. The local restrictions are $[r,r-a,a+1]$ MDS codes. Maximal recoverability requires correction of all erasures obtained by taking $a$ coordinates from each group and then $h$ further distinct coordinates.

For $a+2\le h\le n/r$, Proposition 3.2 states

$$
q\ge \left(\frac{n/r}{h-1}-1\right)\binom{r}{a+1}-4.
$$
Here the $-4$ is outside the product. For $(n,r,h,a,q)=(45,15,3,1,47)$, both inequalities on $h$ hold with equality and the right-hand side is $97/2$. Since $q$ is integral, the proposition requires $q\ge49$. [Proposition 3.2, equation (6), pp. 8–10](https://arxiv.org/pdf/1710.10322v3#page=9)

## Correspondence to capped selections

A hypothetical rank-39 prefix for the 45-leaf tree generates a code of dimension 39. Each local restriction has parameters $[15,14,2]$ because it has rank 14 and its single defining check is nonzero on each coordinate. The three checks extend to a basis of the six-dimensional space of parity checks, giving three additional global checks. Complementation identifies independent 39-column sets with correctable erasures, and the cap of 14 makes these six-element erasures exactly the sets meeting each block. This gives the parameters used in Proposition 3.2. [Rank-39 module](../../D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ThreeBlockRank39Obstruction.lean)

The Lean proof uses the three-dimensional quotient of the common local-check kernel by the row code. The functionals given by the three global checks would identify that quotient with the three-dimensional global check space. Thus the two-coordinate directions are the quotient form of the directions in Claims 3.3 and 3.4. The finite projective argument counts nonzero functionals and yields a meeting fraction of at least $30240/42883$ for each of the three families. It proves the field-47 contradiction using the exact instance. [Finite incidence module](../../D5/S3/Combinatorics/Matroids/PhylogeneticGreedoid/ProjectiveIncidenceOverF47.lean) · [Problem dossier](../../Problems/grinberg-liber-2026-phylogenetic-linear-field-size-refutation.md)
