---
bibkey: banerjee2022parity
authors: Koustav Banerjee, Sreerupa Bhattacharjee, Manosij Ghosh Dastidar, Pankaj Jyoti Mahanta, Manjil P. Saikia
year: 2022
title: Parity biases in partitions and restricted partitions
doi: 10.1016/j.ejc.2022.103522
url: https://arxiv.org/abs/2111.10590v2
claim: "Problem 6.3 asks for opposite eventual strict majority signs when excluding size k alone and when excluding both 1 and k, for every integer k greater than 2, and for the asymptotic behavior of the threshold."
strata_touched:
  - D5/S3/Combinatorics/Partitions/RestrictedEulerCancellation
license: citation-only
triage: anchor
---

# Parity biases in partitions and restricted partitions

## Original source

*European Journal of Combinatorics* **103** (2022), article 103522, DOI 10.1016/j.ejc.2022.103522. The versioned source is https://arxiv.org/abs/2111.10590v2. PDF pp. 1–2 define ordinary partitions, the numbers of odd and even parts counted with multiplicity, and the classes obtained by excluding every size in a set. Definitions 1.1–1.2 use strict majority classes. Problem 6.3 on p. 17 asks for odd majority to win with $S=\{k\}$ and even majority with $S=\{1,k\}$ for all integers $n>N(k)$, for each integer $k>2$. The problem also asks about the threshold asymptotically. The original Theorems 1.3 and 1.5 give the base signs for unrestricted partitions at positive $n\ne2$ and partitions without ones at $n>7$, respectively. The solution takes the least common threshold. [Journal record](https://doi.org/10.1016/j.ejc.2022.103522) · [Definitions and base theorems](https://arxiv.org/pdf/2111.10590v2#page=2) · [Problem 6.3](https://arxiv.org/pdf/2111.10590v2#page=17) · [Solution dossier](../../Problems/banerjee-et-al-2022-parity-bias-problem-6-3.md)

## Applicable prior results and finite scope

- Byungchan Kim and Eunmi Kim, *Refined parity biases in integer partitions*, **Discrete Mathematics** 346(4) (2023), 113308, Theorem 2, is credited with the first sign for the same forbidden set $\{2r+1\}$, $r\ge1$, in Mahanta–Saikia–Sarma v2, Theorem 1.3. This is partial prior coverage of the odd-$k$ eventual sign. The secondary wording “all positive integers $n$” fails. The counts $(p_o,p_e,\mathrm{ties})$ are $(1,1,0)$ at $n=2$ for every odd $k\ge3$, and $(2,2,0)$ at $(n,k)=(4,3)$. The primary DOI and institutional abstract locate the article. Its Theorem 2 text and exact finite range remain unverified. [Kim–Kim DOI](https://doi.org/10.1016/j.disc.2022.113308) · [Primary institutional record](https://pure.seoultech.ac.kr/en/publications/refined-parity-biases-in-integer-partitions/) · [Secondary Theorem 1.3](https://arxiv.org/pdf/2301.09845v2#page=2)
- Pankaj Jyoti Mahanta, Manjil P. Saikia and Abhishek Sarma give a $q$-series proof of the no-one sign for $n\ge8$ in *Biases in Non-Unitary Partitions*, Theorem 3.1. This gives the second inequality of Problem 6.3 in the inactive exclusion range $8\le n<k$. Theorem 3.2 treats residue-class comparisons in the no-one population, with no additional forbidden size. [Theorem 3.1, p. 3](https://arxiv.org/pdf/2301.09845v2#page=3) · [Proof and Theorem 3.2, §3](https://arxiv.org/pdf/2301.09845v2#page=4)
- Kim–Kim–Lovejoy, *Parity bias in partitions*, gives the unrestricted sign and the unrestricted odd-majority limit $1/\sqrt2$, the latter also reported by Li–Zhao. Kim–Kim, *Parity bias for the partitions with bounded number of appearances of the part of size 1*, gives eventual even majority and related asymptotics in its publisher abstract. At bound zero the population is the no-one base population. The abstract gives no formula for a second deleted size. [Kim–Kim–Lovejoy DOI](https://doi.org/10.1016/j.ejc.2020.103159) · [Li–Zhao introduction](https://arxiv.org/pdf/2404.04588v1#page=2) · [Kim–Kim original publisher abstract](https://link.springer.com/article/10.1007/s11139-023-00775-5)
- Li–Zhao's Theorem 1 uses finite allowed sets. Their later conjecture concerns paired progressions. Schlosser–Zhou's Theorem 1.3 assumes a symmetric pair of residue classes. Gray–Payne–Swisher–Watson's comparisons, including avoidance of $\{1,3\}$ in their model, fix perimeter. These results have different domains from the growing-weight, isolated-size deletion in Problem 6.3. [Li–Zhao](https://arxiv.org/abs/2404.04588v1) · [Schlosser–Zhou](https://arxiv.org/pdf/2408.14365v2#page=3) · [Gray–Payne–Swisher–Watson](https://arxiv.org/pdf/2608.00421v1#page=3)

The checked literature gives the partial coverage above. A full earlier resolution for even $k$ in the first sign, the second sign with active deletion, the $k$-dependent limits, or stabilization of the least threshold was not located in the bounded search. Historical priority remains unverified.
