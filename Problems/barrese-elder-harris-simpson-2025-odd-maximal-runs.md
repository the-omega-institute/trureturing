---
slug: barrese-elder-harris-simpson-2025-odd-maximal-runs
bibkey: barrese2025enumerating
doi: 10.26493/2590-9770.1883.9e1
url: https://arxiv.org/abs/2504.06466v1
triage: theorem
motivation_gids:
  - D5/S1/Recurrence/Algebraic/KurkovNestedStirlingIdentity.result
---

# The odd maximal-run entries of the flattened Fubini ranking triangle

## Problem

Barrese, Elder, Harris and Simpson display

$$
s(2j+1,j-1)=\sum_{i=0}^{j-1}E_2(2j+1,i)2^i
$$

in Conjecture 4.4, equation (2) in arXiv v1 and equation (4.1) in the journal's accepted manuscript. Both editions repeat the formula in §6. The paragraph introducing Table 2 specifies odd length and the largest possible number of runs, and the paragraph after the formula names A112487. The accepted manuscript qualifies the reported agreement by the displayed table range $n\leq10$, $k\leq5$. The last nonzero entries of the odd table rows are $1,2,10,82,938$. [arXiv v1, §4.1, p. 14](https://arxiv.org/pdf/2504.06466v1#page=14) · [Journal accepted manuscript, §4.1, p. 19](https://adam-journal.eu/index.php/ADAM/article/download/1883/1715#page=19)

Conjecture 4.3 concerns the total count by length. Conjecture 4.4 concerns the odd extremal run count. [Conjecture 4.3 issue](https://github.com/the-omega-institute/trureturing/issues/37567)

## Motivation

The maximum number of runs at odd length forces their lengths. This reduces the count for rankings with ties to a count of leaders and peaks. The first-kind Stirling coefficients in that count also appear in the frozen Kurkov identity for a different explicit sum.

## Gap

- *Run polynomials of strictly flattened Fubini rankings*, published by the GitHub account xieboyan1 in the 26 November 2026 commit, already proves the corrected odd extremal count and the occupied-rank refinement in the section “The extremal odd lengths.” The manuscript removes the unique minimum before counting support, so its variable counts suffix ranks. Multiplying its displayed $u^{2j-1}(1+u)A_j((1+u)/u)$ by $u$ restores the removed rank. Its $A_j$ counts internal descents, so writing $r=d+1$ for the terminal-descent convention gives exactly $P_j(u)$ below for $j\geq1$. It also identifies the support triangle with A112486. In its fixed-alphabet count the unique initial minimum is already removed, and the remaining terminal/peak choices yield $e_j(1,\ldots,m)=c(m+1,m+1-j)$. The proof below gives the same count by fixing the first leader and summing over its value, and derives the diagonal generating function directly from the two recurrences. [Prior manuscript, commit 3ea72b8](https://github.com/xieboyan1/strictly-flattened-fubini-rankings/blob/3ea72b8faa21200ed178b328ed83138dc21c9416/paper/strictly-flattened-rankings.tex) · [A112486](https://oeis.org/A112486/internal)
- Gessel and Stanley's 1978 Proposition 1.2, equation (4), and Theorem 2.1 give the first-kind diagonal generating function with the terminal-descent convention. The numerical weighted specialization also predates the Fubini-ranking question. OEIS A112487, contributed by Wolfdieter Lang on 12 September 2005, records Vladeta Jovovic's 11 July 2007 relation $\operatorname{A112487}(j)=2\operatorname{A032188}(j+1)$ for $j>0$, using A032188's actual offset $1$. A032188 carries Tom Copeland's 15 September 2011 diagonal formula, stated with an offset-zero reindexing. With his index $j+1$, its summand is $c(t,t-j)/2^{t+1}$, where $t=j+q-1$ for his summation index $q\geq1$. For $j>0$ terms with $1\leq t\leq j$ vanish. Seiichi Manyama's 23 November 2025 formula on the same record gives the same specialization in the actual offset-one indexing. A340556 was contributed by Peter Luschny on 5 February 2021. [Gessel–Stanley](https://doi.org/10.1016/0097-3165%2878%2990042-0) · [A112487](https://oeis.org/A112487/internal) · [A032188](https://oeis.org/A032188/internal) · [A340556](https://oeis.org/A340556/internal)
- Cayley permutations are the standard carrier after packing. Mor and Fraenkel's *Cayley permutations* (1984) is a historical source. Bean, Bell and Ollson's *The insertion encoding of Cayley permutations*, arXiv first posted 13 May 2025, defines the same packed carrier and treats insertion encoding for pattern-avoidance classes. Nabawanda, Rakotondrajao and Bamunoba's *Run distribution over flattened partitions* (2020), Proposition 3 and the following corollary, give the maximum-run bound for ordinary permutations. Their Theorem 19 on the correspondence with set partitions also gives the distinct-letter extremal case, namely the $j$-pair matchings of $[2j]$, counted by $(2j-1)!!$ with the empty matching counted once. Baril and Ramírez (arXiv 20 October 2024, journal publication 9 March 2026) refine ordinary flattened permutations by runs and right-to-left minima. Flattened Catalan words in Baril, Harris and Ramírez (2024) use the Catalan growth restriction and weak inequalities. Buck et al. (2023 preprint) impose Stirling's doubled-letter nesting rule on the flattened objects. The Stirling permutations in this note index the Eulerian coefficients, while the counted objects are competition rankings with arbitrary tie multiplicities. [Mor–Fraenkel](https://doi.org/10.1016/0012-365X%2884%2990136-5) · [Bean–Bell–Ollson](https://arxiv.org/abs/2505.08480) · [Nabawanda et al.](https://arxiv.org/abs/2007.03821) · [Baril–Ramírez](https://arxiv.org/abs/2410.15434v1) · [Flattened Catalan words](https://arxiv.org/abs/2405.05357v1) · [Flattened Stirling permutations](https://arxiv.org/abs/2306.13034v2)
- Jack Boncompagni's preprint of 23 May 2026 gives an equivalent fixed-first-leader count through the open comb polytope in Remark 4.7, equation (4.1). Fix $L_0=m-t+1$ and set $x_i=m-L_{j+1-i}+2$ and $y_i=m-U_{j+1-i}+1$ for $1\leq i\leq j$. These are precisely the integer points with $0<x_1<\cdots<x_j<t+1$ and $0<y_i<x_i$ in the $(t+1)$-dilate of the open comb, with inverse $L_{j+1-i}=m+2-x_i$ and $U_{j+1-i}=m+1-y_i$. The strict tooth inequality uses the extra unit in $x_i$, so it allows $U_i=L_i$ in the word. Boncompagni identifies this lattice-point count with $c(t,t-j)$. [Boncompagni, §4 and Remark 4.7, pp. 6, 9](https://arxiv.org/pdf/2605.24586v1#page=9) · [Submission history](https://arxiv.org/abs/2605.24586v1)
- Barrese, Elder, Harris and Simpson posted arXiv v1 on 8 April 2025 at 22:17:56 UTC. The journal manuscript reports receipt on 12 May 2025 and acceptance on 6 May 2026. The journal posted the watermarked accepted manuscript on 25 May 2026 in its *Accepted Manuscripts* issue. The accepted manuscript's linked word routine uses weak ascents and weakly increasing leaders, so it counts a different family. [arXiv history](https://arxiv.org/abs/2504.06466) · [Journal record](https://adam-journal.eu/index.php/ADAM/article/view/1883) · [Linked word routine](https://github.com/antman1935/antman1935.github.io/blob/534fd1b5ef1adc475d8eb24412e99e486483e709/scripts/flattened_words.js#L66)
- Barrese, Elder, Harris and Simpson proposed the connection between the competition-ranking count and A112487. The prior manuscript establishes that connection and the support result. The direct proof below also gives a positive-run counterexample to the equation as printed in both editions. [arXiv v1, §4.1](https://arxiv.org/pdf/2504.06466v1#page=14) · [Prior manuscript](https://github.com/xieboyan1/strictly-flattened-fubini-rankings/blob/3ea72b8faa21200ed178b328ed83138dc21c9416/paper/strictly-flattened-rankings.tex)

## Route

Let $s(n,k)$ count competition rankings of length $n$ whose $k$ maximal contiguous strictly increasing runs have strictly increasing first entries. Write $c(t,b)=\left[{t\atop b}\right]$ for the unsigned Stirling number of the first kind, with $c(0,0)=1$ and with value zero for $b<0$ or $b>t$. Write $T(j,r)$ for OEIS A340556, which counts Stirling permutations of order $j$ by strict internal descents plus a final descent when $j>0$. A Stirling permutation of order $j$ uses two copies of each letter of $[j]$, with only letters greater than $i$ between the two copies of $i$. The empty permutation gives $T(0,0)=1$.

**Theorem.** For every integer $j\geq 0$, the largest number of runs at length $2j+1$ is $j+1$, and

$$
s(2j+1,j+1)
 =\sum_{t\geq1}2^{-t}\left[{t\atop t-j}\right]
 =\sum_{r=0}^{j}T(j,r)\,2^r
 =\operatorname{A112487}(j).
$$

The first sum converges absolutely. More precisely, if $P_j(y)$ counts these rankings by the number of occupied ranks, then

$$
P_j(y)=\sum_{r=0}^{j} T(j,r)\,y^{2j+1-r}(1+y)^r.
$$

In particular, $s(1,1)=1$, and the odd extremal entries at lengths $3,5,7,9$ are $2,10,82,938$. For the convention $D(j,d)$ counting only strict internal descents, the answer at $j\geq1$ is $2\sum_{d=0}^{j-1}D(j,d)2^d$.

### Competition rankings and shape at maximum run count

A competition ranking records the positions of tie classes in sorted order, with the first class ranked $1$ and a class of multiplicity $a$ causing the next occupied rank to increase by $a$. Replace the $h$ occupied ranks, in increasing order, by $1,\ldots,h$. This gives a word that uses every letter of $[h]=\{1,\ldots,h\}$, also called a packed word or a Cayley permutation. Its inverse sends letter $i$, of multiplicity $a_i$, to rank $1+\sum_{u<i}a_u$. Both maps preserve $<$, $=$ and $>$ between any two entries. They therefore preserve the maximal strict ascent runs and the comparisons between their first entries. [Source definition and reduced content, arXiv v1, §§1–3](https://arxiv.org/pdf/2504.06466v1) · [Accepted manuscript, Lemma 3.4](https://adam-journal.eu/index.php/ADAM/article/download/1883/1715#page=8)

A nonfinal run cannot have length one. Its only entry would be its leader, which is smaller than the next leader by flattening, so the strict ascent would continue across the purported boundary. With $k$ runs the length is therefore at least $2(k-1)+1$. At length $2j+1$ and $k=j+1$ equality forces run lengths $2,\ldots,2,1$. The bound is attained by the packed word obtained by writing $1$ once and each of $2,\ldots,j+1$ twice in increasing order. For $j=0$ this word consists only of $1$.

Consequently the extremal words over any ordered alphabet are exactly

$$
(L_0,U_1,L_1,U_2,L_2,\ldots,U_j,L_j),
\qquad L_0<L_1<\cdots<L_j,\quad U_i\geq L_i\quad(1\leq i\leq j).
$$

The inequality $U_i\geq L_i$ cuts the strict run between $U_i$ and $L_i$, including equality there. The inequalities $L_{i-1}<L_i\leq U_i$ give every required ascent. The word thus uniquely determines the leaders and peaks and conversely. The case $j=0$ has one leader and no peaks.

### Alphabet count and the packed support condition

For $m\geq0$, let $A_j(m)$ be the number of extremal words on $[m]$ with arbitrary support. Fix $L_0=m-t+1$ for $1\leq t\leq m$. The allowed $j$ subsequent leaders give distinct integers $m-L_i+1$ in $\{1,\ldots,t-1\}$, listed in decreasing order. For each leader $L_i$ the number of choices for $U_i$ is $m-L_i+1$, independently across $i$. Thus

$$
A_j(m)=\sum_{t=1}^{m}e_j(1,\ldots,t-1)
      =\sum_{t=1}^{m}c(t,t-j).
$$

Here $e_j$ is the elementary symmetric polynomial of degree $j$, with $e_0=1$ and $e_j=0$ when $j$ exceeds the number of inputs. The second equality follows by extracting the coefficient of $z^{t-j}$ in $z(z+1)\cdots(z+t-1)$, with negative-degree coefficients taken as zero. This product has coefficients $c(t,b)$ by the first-kind Stirling recurrence, which places the new element in its own cycle or inserts it after any existing element.

Let $p_{j,h}$ be the number of extremal packed words with $h$ letters, equivalently the number of the competition rankings with $h$ occupied ranks. Each such word expands to exactly $\binom{m}{h}$ words over $[m]$, one for each choice of its sorted support. Packing is unique, so

$$
A_j(m)=\sum_{h=1}^{2j+1}p_{j,h}\binom{m}{h}.
$$

The identity $\sum_{m\geq h}\binom{m}{h}x^m=x^h/(1-x)^{h+1}$ gives $\sum_{m\geq0}2^{-m-1}\binom{m}{h}=1$. Hence every packed word has total weight exactly one. In particular,

$$
P_j(1)
 =\sum_{m\geq0}2^{-m-1}A_j(m)
 =\sum_{t\geq1}c(t,t-j)\sum_{m\geq t}2^{-m-1}
 =\sum_{t\geq1}2^{-t}c(t,t-j).
$$

The first series converges because $A_j(m)\leq m^{2j+1}$. Interchanging the two nonnegative sums is valid, and the resulting diagonal sum converges absolutely.

### First-kind diagonal and its Eulerian numerator

Set

$$
F_j(x)=\sum_{t\geq1}c(t,t-j)x^t,\qquad
B_j(x)=\sum_{r=0}^{j}T(j,r)x^{j-r}.
$$

The classical first-kind diagonal identity of Gessel and Stanley says

$$
F_j(x)=\frac{x^{j+1}B_j(x)}{(1-x)^{2j+1}}.
$$

For $j\geq1$ the identity follows from their Proposition 1.2, equation (4), and Theorem 2.1. Their equation (5) has a misprinted coefficient subscript, $B_{2j-i+1,i}$ in their notation with row parameter renamed to $j$. The coefficient of $x^i$ is $B_{j,2j-i+1}$. Indeed, their polynomial reciprocity is $g_j(t)=f_j(-t)$. For any polynomial $p$ the rational generating functions satisfy $\sum_{t\geq1}p(-t)x^t=-\bigl(\sum_{t\geq0}p(t)z^t\bigr)|_{z=1/x}$, as follows on the basis $p(t)=\binom{t}{k}$ by the binomial series. Applying this to their equation (4) reverses the numerator with exponent $2j+1-r$. The base $j=0$ here uses a sum starting at $t=1$. [Gessel–Stanley, 1978, pp. 26–27](https://math.mit.edu/~rstan/pubs/pubfiles/29.pdf#page=3) · [DOI](https://doi.org/10.1016/0097-3165%2878%2990042-0)

For a direct verification, $F_0=x/(1-x)$ and $B_0=1$. For $j\geq1$ put $d_j(t)=c(t,t-j)$. For $t\geq2$ the cycle recurrence gives $d_j(t)-d_j(t-1)=(t-1)d_{j-1}(t-1)$, also at the zero boundary. Since $d_j(1)=0$, this gives $(1-x)F_j=x^2F'_{j-1}$.

In a Stirling permutation the two copies of its largest letter are adjacent. Inserting the new adjacent pair into a nonempty order-$(j-1)$ permutation of $r$ descents preserves the descent count in exactly $r$ gaps. Those gaps are the strict internal descents and the gap after the last entry. At an internal gap, the new pair replaces the old adjacency by an ascent into the pair and a descent out of it. At the final gap it replaces the old terminal descent by the new one. At the initial gap it adds a descent out of the pair. Thus the other $2j-1-r$ gaps add a descent. Deleting the pair is inverse to insertion. With $T(1,1)=1$ this yields

$$
T(j,r)=rT(j-1,r)+(2j-r)T(j-1,r-1)
$$

for $0\leq r\leq j$, with out-of-range terms zero. The formula also gives the order-one row directly from $T(0,0)=1$. Multiplying by $x^{j-r}$ and summing shows that

$$
B_j(x)=\bigl(j+(j-1)x\bigr)B_{j-1}(x)+x(1-x)B'_{j-1}(x).
$$

Substituting the claimed expression for $F_{j-1}$ into $F_j=x^2F'_{j-1}/(1-x)$ gives the same numerator recurrence by the product rule. This proves the identity by induction. It is valid as a formal series and may be evaluated at $x=1/2$, since $c(t,t-j)=e_j(1,\ldots,t-1)\leq t^{2j}$ for $t\geq1$.

Now $F_j(1/2)=2^j B_j(1/2)=\sum_{r=0}^{j}T(j,r)2^r$. The A340556 terminal descent shifts the internal-only column by one for $j\geq1$, so $T(j,r)=D(j,r-1)$ when $1\leq r\leq j$. The zero row remains $(1)$, giving $F_0(1/2)=1$. The absolute index convention of A112487 is $j=0,1,2,\ldots$, as its offset and indexed table confirm. [A340556](https://oeis.org/A340556/internal) · [A112487](https://oeis.org/A112487/internal) · [Indexed table](https://oeis.org/A112487/b112487.txt)

For the support refinement, the two expressions for $A_j(m)$ give

$$
\sum_{m\geq0} A_j(m)x^m
 =\frac{F_j(x)}{1-x}
 =\frac{1}{1-x}\,P_j\!\left(\frac{x}{1-x}\right).
$$

Set $x=y/(1+y)$, which is a valid formal substitution. The resulting expression is $P_j(y)=\sum_{r=0}^{j}T(j,r)y^{2j+1-r}(1+y)^r$. In particular $P_0(y)=y$ and $P_2(y)=2y^3+5y^4+3y^5$.

## Falsifier

At $j=2$ the printed left side is $s(5,1)=1$. A one-run word has all entries distinct and in strictly increasing order, so its unique competition ranking is $(1,2,3,4,5)$. The cited A340556 convention gives $T(5,0)+2T(5,1)=0+2=2$. Under the internal-only convention the right side is $D(5,0)+2D(5,1)=1+2\cdot52=105$. Indeed, the order-five A340556 row is $(0,1,52,328,444,120)$ for $r=0,\ldots,5$. The corrected entry at this length is $s(5,3)=10$. The counterexample uses a positive run count and applies to both readings of “descent.” The corrected expression changes the run index to $j+1$, uses Eulerian row $j$, and includes that row's full range $0\leq r\leq j$. [A340556](https://oeis.org/A340556/internal) · [A112487](https://oeis.org/A112487/internal)

## Evidence

At $j=0$ the only ranking is $(1)$ and the diagonal sum is $\sum_{t\geq1}2^{-t}=1$. At $j=1$ the two rankings are $(1,2,2)$ and $(1,3,2)$, giving $P_1(y)=y^2+y^3$. At $j=2$, $(1,2,2,3,3)$ packs the ranking $(1,2,2,4,4)$, whose runs begin with $1,2,4$. The row $(0,1,2)$ gives $s(5,3)=10$ and $P_2(y)=2y^3+5y^4+3y^5$. The five odd extremal entries displayed in Table 2 are $1,2,10,82,938$. [Table 2](https://arxiv.org/pdf/2504.06466v1#page=14) · [A112487 indexed table](https://oeis.org/A112487/b112487.txt)

The independent review by behs44-source-proof verified the source editions, the written argument and the index conventions. Its transient Lean checks covered the natural-number length bound and saturation and the arithmetic of the recurrence-defined second and fifth Eulerian rows. The ranking-to-series bridge and general identities have a written proof.

## Triage

The printed equation in both editions fails at a positive run count. The intended odd maximal-run equality and its support refinement hold for every integer $j\geq0$. The scope is the last nonzero entries in odd rows of $s(n,k)$. Conjecture 4.3 and the general distribution have separate targets. [Issue #37710](https://github.com/the-omega-institute/trureturing/issues/37710) · [Preregistration](https://github.com/the-omega-institute/trureturing/issues/37710#issuecomment-7315521186)

## ASSUMED-UNVERIFIED

The November manuscript establishes prior publication of this identity and refinement. Priority before that manuscript remains unverified. The journal comparison reaches the public accepted manuscript. The inspected publisher record supplied no separate typeset issue version. A complete Lean proof of the ranking-to-series bridge remains unverified. [Prior commit](https://github.com/xieboyan1/strictly-flattened-fubini-rankings/commit/3ea72b8faa21200ed178b328ed83138dc21c9416) · [Journal record](https://adam-journal.eu/index.php/ADAM/article/view/1883)
