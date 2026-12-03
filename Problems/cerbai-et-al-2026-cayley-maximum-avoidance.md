---
slug: cerbai-et-al-2026-cayley-maximum-avoidance
bibkey: cerbai2026pattern
doi: null
url: https://ajc.maths.uq.edu.au/download/94/ajc_v94_p267.pdf
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Permutation/Cayley/MaximumAvoidanceRefutation.result
---

# Equal-maximum counterexamples to Cayley avoidance Conjecture 8.8

The length-five Cayley words that avoid `1122` number 520, and those that avoid `1112` number 522. In the class with maximum exactly three the counts are 135 and 137, respectively. Both patterns have maximum two.

## Problem

Cerbai, Claesson, Ernst and Golab first require $p,q$ to be Cayley permutations of the same length. Both the final journal paper, §8, p. 296, and arXiv v1, §8, p. 28, print Conjecture 8.8 as “If $\max(p)\leq\max(q)$, then $|\mathrm{Cay}_n(p)|\geq|\mathrm{Cay}_n(q)|$.” The immediately preceding sentence speaks of “the number of Cayley permutations avoiding the two patterns.” In its containment paragraph, arXiv v1 prints weak inequalities between the positions. The journal explicitly prints strict inequalities, which govern the counts below. The journal defines $\mathrm{Cay}(p)[n]$ in §4, p. 280, for length $n$ with all maxima included, and $\mathrm{Cay}_k(p)[n]$ in §8, p. 293, for length $n$ and maximum exactly $k$. The displayed conjecture leaves the length argument off the subscripted expression. We consider the length-$n$ total and the length-$n$ count at a common, independently specified maximum $k$. Treating both indices as the same gives the slice of ordinary permutations. The pair 1122 and 1112 ties there at length five with 120 avoiders each. [Journal PDF](https://ajc.maths.uq.edu.au/download/94/ajc_v94_p267.pdf) · [arXiv v1 PDF](https://arxiv.org/pdf/2407.19583v1) · [arXiv v1 conjecture in HTML](https://arxiv.org/html/2407.19583v1#S8.Thmtheorem8)

Write $A_k(p)=|\mathrm{Cay}_k(p)[5]|$ and $A(p)=|\mathrm{Cay}(p)[5]|$. A Cayley permutation of maximum $k$ is a word over $[k]=\{1,\ldots,k\}$ that uses every letter. Containment uses a subsequence with the same strict comparisons and equalities as the pattern, in the sense of §4. In a length-five host, a length-four occurrence leaves exactly one position out. For $p=1122$ the four retained entries must be $a,a,b,b$ for some $a<b$. For $q=1112$ they must be $a,a,a,b$. [Journal PDF, §4](https://ajc.maths.uq.edu.au/download/94/ajc_v94_p267.pdf#page=14)

## Motivation

A comparison based only on the pattern maximum would force equal counts for any pair with equal maxima, by applying the inequality twice with the patterns swapped.

## Gap

The earlier ordinary-word table allows unused alphabet letters. To read off the Cayley comparison, one must isolate the exact-maximum strata or count packed words directly.

## Route

### Exact enumeration

| Maximum $k$ | All Cayley words | Contain $1122$ | Contain $1112$ | Avoid $1122$ | Avoid $1112$ |
|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 0 | 0 | 1 | 1 |
| 2 | 30 | 6 | 6 | 24 | 24 |
| 3 | 150 | 15 | 13 | 135 | 137 |
| 4 | 240 | 0 | 0 | 240 | 240 |
| 5 | 120 | 0 | 0 | 120 | 120 |
| Total | 541 | 21 | 19 | 520 | 522 |

At $k=1$ the only word is $11111$, which avoids both patterns. At $k=2$ there are $2^5-2=30$ surjections. A containing word is obtained by inserting a $1$ or $2$ in one of the five gaps of the pattern. For insertion of $a$, crossing a copy of $a$ leaves the output unchanged. Crossing a different letter strictly increases the number of non-$a$ letters before the inserted $a$, which distinguishes the resulting gap classes. Equivalently, the output is determined by which run of $a$'s between successive non-$a$ letters gains one copy. Thus there are $5-m_a$ outputs for insertion of $a$, where $m_a$ is its multiplicity in the pattern. The two insertion choices have different contents. The total is $5-m_1+5-m_2=6$ for each pattern.

At $k=3$ inclusion–exclusion gives $3^5-3\cdot 2^5+3=150$ surjections. Inserting the missing letter into any of the five gaps of the pattern relabeled onto a two-element subset of $[3]$ gives $3\cdot 5=15$ insertion descriptions. For $1122$, the inserted letter is the unique singleton. Its value and position recover the insertion, so all descriptions yield distinct words. For $1112$, each containing word has one letter $a$ of multiplicity three and two singletons. An insertion description is recovered by choosing the singleton retained in the occurrence. A singleton is eligible exactly when its value exceeds $a$ and it lies after the last $a$. Both singletons are eligible exactly when $a=1$ and both appear after the three $1$'s. These are the two words $11123$ and $11132$. They each have two descriptions, and all other containing words have one. This gives $15-2=13$.

At $k=4$ exactly one letter repeats. There are $4\binom{5}{2}3!=240$ such words. Neither pattern can occur, since $1122$ requires two distinct repeated letters and $1112$ requires a triple. At $k=5$ all $5!=120$ words avoid both. The class $k=0$ and all $k>5$ are empty at length five.

Both patterns have length four and maximum two. The weak premise holds, while $A_3(1122)=135<137=A_3(1112)$ and $A(1122)=520<522=A(1112)$. Both inequalities contradict the proposed weak comparison. For this pair, lengths through four give equal counts in every maximum class. At lengths below four all words avoid both. At length four, a containing Cayley word is exactly the pattern itself because the occurrence uses every position and both words already use consecutive ranks.

## Falsifier

At length five, the proposed inequality predicts at least as many avoiders of $1122$ as of $1112$. The excess of two avoiders of $1112$ occurs in the maximum-three stratum and survives the sum over maxima.

## Evidence

### Published enumerations

Jelínek and Mansour, *Wilf-Equivalence on $k$-ary Words, Compositions, and Parking Functions*, EJC 16(1) (2009), R58, §1.1, §1.4, Appendix A Table 1 and reference [16], distinguish the $1112,1121$ class from $1122$ for avoidance in ordinary words. Their linked companion table reports $2{,}915$ for $1122$ and $2{,}935$ for $1112$ in the $[5]^5(\tau)$ column. Its first table identifies the carrier, and the two entries appear in the corresponding archived table as well. Burstein and Mansour, EJC 9(2), R3 (2002), §6.2, study $1112$ as $v_{3,0}$ and give a word-count recurrence in Theorem 13 and its Wilf class moves in Corollary 14. [Jelínek–Mansour paper](https://doi.org/10.37236/147) · [Companion table](https://math.haifa.ac.il/toufik/enumerative/tablewords456.html) · [Archived table](https://web.archive.org/web/20131016090255id_/http://math.haifa.ac.il/toufik/enumerative/tablewords456.html) · [Burstein–Mansour paper](https://doi.org/10.37236/1675)

The companion counts allow unused alphabet symbols. By CCEG Lemma 8.2, each five-letter-alphabet word of support size $i$ is uniquely a choice of the $i$ used symbols and an avoiding Cayley word of maximum $i$. Relabeling the support in increasing order preserves both equalities and strict comparisons. Thus the published ordinary-word count $B(p)$ is $\sum_i\binom5i A_i(p)$. For either pattern the terms with $i\ne3$ sum to $5+10\cdot24+5\cdot240+120=1565$. The rows recover $A_3(1122)=(2915-1565)/10=135$ and $A_3(1112)=(2935-1565)/10=137$. Since the two patterns differ only at $i=3$, the ordinary-word difference $20$ is the Cayley total difference $2$ multiplied by $\binom53$. Kasraoui's Proposition 1.1 is an antecedent of this sort of transfer for ordered partitions avoiding permutation patterns, with an inverse permutation in the word count. CCEG's Lemma 8.2 applies directly here to patterns with repetitions. [Companion table](https://math.haifa.ac.il/toufik/enumerative/tablewords456.html) · [CCEG, Lemma 8.2](https://ajc.maths.uq.edu.au/download/94/ajc_v94_p267.pdf#page=28) · [Kasraoui, Proposition 1.1](https://arxiv.org/pdf/1307.0495)

Moreover, CCEG §4 in both versions already gives an equal-maximum length-four pair with unequal Cayley totals, $|\mathrm{Cay}(1342)[7]|=33{,}712$ and $|\mathrm{Cay}(1423)[7]|=33{,}710$. Taking the smaller count first also contradicts the weak comparison for totals. Since totals are sums over the maximum classes, this orientation must have a reversal in at least one maximum class as well. The $1122,1112$ calculation is an independent derivation and verification of this example. Its finite distinction follows from the prior tables. The earlier table already determines the finite difference. [Journal, §4, p. 280](https://ajc.maths.uq.edu.au/download/94/ajc_v94_p267.pdf#page=14) · [arXiv v1, §4](https://arxiv.org/pdf/2407.19583v1)

## Triage

### Separate strict-maximum comparison

With a common fixed host maximum the strict-premise variant is already false at the pattern length. Let $s,t$ have length $m$ and $\max(s)=k<\max(t)$. In the length-$m$, maximum-$k$ class only $s$ contains $s$, because the only length-$m$ selection uses every position and both the pattern and the word are Cayley permutations. All words in the class avoid $t$. In particular $s=11,t=12,m=2,k=1$ gives $0<1$ avoiders. CCEG use exactly this observation in §8, p. 295, preceding Conjecture 8.7, in their analysis of Cayley-max-equivalence. [Journal, §8, p. 295](https://ajc.maths.uq.edu.au/download/94/ajc_v94_p267.pdf#page=29)

For the strict-premise comparison of unrestricted totals, the supplied exhaustive screen found zero reversals through host length eight. For each host and pattern length below the host length, the screen standardized every subsequence and counted each resulting pattern once per host. It then compared the greatest containment count at the lower pattern maximum to the least containment count at the higher maximum. At equal lengths each pattern removes exactly one host from the unrestricted count, and longer patterns occur in no host. The unrestricted comparison for strictly unequal maxima remains unsettled here beyond the finite screen.

### Formal statement

Lean represents positions by `Fin n` and a word of maximum $k$ by a surjection from `Fin n` to `Fin k`. A positive letter $a$ is represented by $a-1$. The occurrence predicate quantifies over a strictly monotone function from pattern positions to host positions and requires the two pairwise equivalences in the journal. The exact-maximum count filters the finite set of functions by surjectivity and avoidance. The unrestricted count is the cardinality of the subtype of avoiding surjections over all alphabet sizes. Surjectivity implies $k\le n$, which makes that subtype equivalent to the finite enumeration over $0,\ldots,n$.

The proposition `claim` is the disjunction of the two readings. In both disjuncts, the patterns have a common length and their maxima satisfy $\max(p)\le\max(q)$. The first disjunct quantifies over all host lengths and all common exact maxima, and the second quantifies over all host lengths and takes the unrestricted counts. The result is literally `¬ claim`, so either disjunct leads to a contradiction. Its proof evaluates actual avoider counts, after proving completeness and absence of duplicates in the finite word enumeration and equivalence of the deletion test to scattered containment at adjacent lengths. [Lean source](../D5/S3/Combinatorics/Permutation/Cayley/MaximumAvoidanceRefutation.lean)

## ASSUMED-UNVERIFIED

The unrestricted strict-maximum comparison beyond host length eight lies outside the finite screen. The formal theorem uses the strict position convention printed in the journal.
