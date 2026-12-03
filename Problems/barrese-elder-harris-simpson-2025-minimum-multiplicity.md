---
slug: barrese-elder-harris-simpson-2025-minimum-multiplicity
bibkey: barreseelderharrissimpson2026flatfubini
doi: 10.26493/2590-9770.1883.9e1
url: https://adam-journal.eu/index.php/ADAM/article/download/1883/1715
triage: theorem
motivation_gids:
  - D5/S0/Asymptotics/WeightedProbability/FiniteInclusionExclusion.capture_event_inclusion_exclusion
---

# Flat Fubini rankings with exactly $j$ ones

## Problem

“How many Fubini rankings with exactly $j$ ones exist under the various flattened definitions?” This dossier concerns item (8) in §6. A competition ranking records the first sorted position of each tied group.

Write $C_{R,L}(n,j)$ for the number of length-$n$ Fubini rankings with exactly $j$ entries of value $1$. The first index specifies the comparison **within maximal runs** and the second specifies the comparison **between consecutive run leaders**. Use $S$ for $<$ and $W$ for $\le$. In §2 these are respectively *flat runs*, *wflat runs*, *flat wruns*, and *wflat wruns*, in the order $(S,S),(S,W),(W,S),(W,W)$. [arXiv v1, pp. 4 and 18](https://arxiv.org/pdf/2504.06466v1) · [Accepted manuscript, pp. 5–7 and 23](https://adam-journal.eu/index.php/ADAM/article/download/1883/1715)

[Source citation](../Library/PermutationPatterns/barreseelderharrissimpson2026flatfubini.md) · [Problem and proposed transfer expression](https://github.com/the-omega-institute/trureturing/issues/37725)

## Motivation

Fixing the multiplicity of the minimum leaves every larger tie class free. The count can therefore use a run transition on the available alphabet followed by inclusion-exclusion over the missing higher letters. The motivation declaration gives the finite inclusion-exclusion identity for weights on another finite sample space. Here the weights are formal monomials and the event is full support on the higher letters.

## Gap

The source paper’s fixed-content formulas already imply both weak-leader answers by summing over the higher multiplicities. An earlier public manuscript already gives the strict-run, strict-leader formula. This dossier gives a common run-leader proof of all four and an explicit product for weak runs with strict leaders. The literature search found no prior all-length weak-run, strict-leader count among the sources cited below.

## Route

### Four scalar products

For $1\le j\le n$, put $q=1+x$ and $p=(1-x)^{-1}$. For each $t\ge1$ define
$$
\begin{array}{c|l}
(R,L)&K_{R,L;t,j}(x)\\ \hline
(S,S)&\mathbf 1_{j=1}\displaystyle\prod_{i=1}^{t-1}(1+xq^i)\\[3pt]
(S,W)&q^{(j-1)(t-1)}
             \displaystyle\prod_{i=0}^{t-2}(1-xq^i)^{-1}\\[3pt]
(W,S)&p^{t-1}\displaystyle\prod_{i=0}^{t-2}(1+xp(p^i-1))\\[3pt]
(W,W)&p^{j(t-1)}
             \displaystyle\prod_{i=0}^{t-2}(1-xp(p^i-1))^{-1}.
\end{array}
$$
All intervals are inclusive. A product over a lower endpoint greater than its upper endpoint equals $1$. In particular, both $1,\ldots,t-1$ and $0,\ldots,t-2$ are empty when $t=1$. Then
$$
\boxed{\displaystyle
C_{R,L}(n,j)=[x^{\,n-j}]
 \sum_{m=1}^{n-j+1}\ \sum_{t=1}^{m}
 (-1)^{m-t}\binom{m-1}{t-1}K_{R,L;t,j}(x).
}
\tag{1}
$$
The answer is zero for $j=0<n$ and for $j>n$. The papers introduce $[n]$ for positive $n$. If the ranking definition is extended to length zero, the empty tuple has no runs and no ones. Its count is $C_{R,L}(0,0)=1$ for all four cases.

### Maximal runs and their weights

Fix an available alphabet $[t]$. Write $v_1=xz,\ v_i=x$ for $2\le i\le t$. The weight $x$ records length and $z$ marks the letter $1$. For a run starting at $a\in[t]$, the series for final letter at most $h\le t$ is zero when $h<a$. For $a\le h\le t$ it is
$$
P_a(h)=v_a\prod_{i=a+1}^{h}(1+v_i)\quad(R=S),\qquad
Q_a(h)=v_a\prod_{i=a}^{h}(1-v_i)^{-1}\quad(R=W).
$$
Each choice of letter multiplicities fixes the sorted run. In the weak case the forced first $a$ is included in $v_a$ and any further copies of $a$ are counted by the factor indexed by $a$. In the strict case the first $a$ is the only copy of $a$.

Let $L_a=P_a(t)$ or $L_a=Q_a(t)$ according to the run comparison. For consecutive leaders $a,b\in[t]$, the preceding run must end at a letter $\ge b$ for strict runs or $>b$ for weak runs. This is precisely the failure of the within-run comparison across the boundary. The resulting transition weights are
$$
\begin{array}{c|c|l}
(R,L)&\text{allowed pair}&T_{ab}\text{ on allowed pairs}\\ \hline
(S,S)&a<b& P_a(t)-P_a(b-1)\\
(S,W)&a\le b& P_a(t)-P_a(b-1)\\
(W,S)&a<b& Q_a(t)-Q_a(b)\\
(W,W)&a\le b& Q_a(t)-Q_a(b).
\end{array}
$$
All other $T_{ab}$ are zero. At equal leaders, every strict run with that leader makes a valid boundary, including a singleton. When consecutive weak runs have equal leaders, the first of them must reach a letter strictly larger than its leader before the next run begins. For example, the ranking $(1,1)$ has two strict runs and one weak run. The ranking $(1,3,1)$ has two runs under either run comparison and equal leaders.

Every nonempty word has a unique decomposition at the positions where the within-run comparison fails. Conversely, concatenating internally sorted runs counted by these transitions and then a final run gives precisely the specified maximal runs. For $e_a$ the coordinate vector at $a$, the series for a first leader $a$ is
$$
F_{t,a}= e_a^{\mathsf T}\sum_{k\ge0}T^k L.
$$
The sum over all first leaders is the issue's $A_t=\mathbf1^{\mathsf T}(I-T)^{-1}L$, with $L$ the column of final-run weights. This identity holds in $\mathbb Z[z][[x]]$. All entries of $T,L$ are divisible by $x$, with coefficients in $\mathbb Z[z]$. Consequently $T^kL$ starts in degree at least $k+1$, and $\sum_{k\ge0}T^k$ is a two-sided inverse of $I-T$ by finite geometric telescoping in each degree.

### Factoring the transfer series

For every $i\in[t]$ let $U_i=1+v_i$ for strict runs and $U_i=(1-v_i)^{-1}$ for weak runs. For $b\in[t]$ set
$$
g_b=
\begin{cases}
1-\prod_{i=b}^{t}U_i^{-1}&(R=S),\\
1-\prod_{i=b+1}^{t}U_i^{-1}&(R=W).
\end{cases}
$$
The transition products give $T_{ab}=L_ag_b$ when $a<b$. If leaders must increase strictly then $T_{aa}=0$. With weak leaders $T_{aa}=L_a$ for strict runs and $T_{aa}=L_ag_a$ for weak runs. Write $H_a=L_a/(1-T_{aa})$.

A weakly increasing sequence of leaders is a strictly increasing sequence of distinct values, each repeated a positive number of times consecutively in the leader sequence. The same representation applies to strictly increasing leaders with every repetition count equal to one. Repeating $b$ contributes powers $T_{bb}^{k}$ for $k\ge0$. Leaving that value for $c>b$ contributes $L_bg_c$. Ending the word at that value contributes $L_b$. It follows that a specified strictly increasing sequence $a=c_1<\cdots<c_r$ contributes $H_a\prod_{h=2}^r g_{c_h}H_{c_h}$. Every subset of $\{a+1,\ldots,t\}$ can be used as the subsequent leaders, giving
$$
F_{t,a}=H_a\prod_{b=a+1}^{t}(1+g_bH_b). \tag{2}
$$

Every eligible word containing $1$ starts with $1$. Each letter is at least its run leader and each leader is at least the first leader. Thus for $j\ge1$ the coefficient of $x^nz^j$ in $A_t$ is already present in $F_{t,1}$. Put $y=xz$. Evaluating (2) gives
$$
\begin{array}{c|l}
(R,L)&F_{t,1}(x,z)\\ \hline
(S,S)& y\displaystyle\prod_{i=1}^{t-1}(1+xq^i)\\[3pt]
(S,W)& \dfrac{y}{1-yq^{t-1}}
            \displaystyle\prod_{i=0}^{t-2}(1-xq^i)^{-1}\\[6pt]
(W,S)& \dfrac{y}{1-y}p^{t-1}
            \displaystyle\prod_{i=0}^{t-2}(1+xp(p^i-1))\\[6pt]
(W,W)& \dfrac{yp^{t-1}}{1-yp^{t-1}}
            \displaystyle\prod_{i=0}^{t-2}(1-xp(p^i-1))^{-1}.
\end{array} \tag{3}
$$
For strict runs and $b\ge2$, $L_b=xq^{t-b}$ and $L_b(1-g_b)=x/q$. With strict leaders $q(1+g_bH_b)=1+xq^{t-b+1}$. With weak leaders $q(1+g_bH_b)=(1-L_b)^{-1}$. These $q$-factors use the $q^{t-1}$ from $L_1=yq^{t-1}$. For weak runs $L_b g_b=xp(p^{t-b}-1)$ when $b\ge2$ and $L_1=y p^{t-1}/(1-y)$. With strict leaders the factor for $b\ge2$ is $1+L_bg_b$. With weak leaders it is $(1-L_bg_b)^{-1}$, and $H_1=yp^{t-1}/(1-yp^{t-1})$. This gives all four rows, including $t=1$. Treating $y$ as a separate variable, their coefficients of $y^j$ are the $K_{R,L;t,j}$ in (1). Equivalently $[x^nz^j]F_{t,1}=[x^{n-j}]K_{R,L;t,j}$. Each denominator in (2) and (3) expands as a unit with constant term $1$ in $x$ after substituting $y=xz$.

### Surjective words, ranks and inclusion-exclusion

A valid competition ranking $r$ satisfies
$$
r_i=1+\#\{k:r_k<r_i\}.
$$
Indeed, in the sorted ranking a tied group occupies consecutive positions and its rank is its first position. Conversely, assigning every tied group its first sorted position puts rank $1$ first, skips exactly the disallowed ranks after each tie and resumes at the next occupied position.

For a surjective word $w$ on $[m]$ with multiplicities $a_1,\dots,a_m>0$, replace every letter $b$ by $1+\sum_{c=1}^{b-1}a_c$. This produces precisely the competition ranks of the tied groups. For any given ranking, list its distinct occupied ranks in increasing order and replace the $b$-th one by $b$. Its tied group multiplicities determine the same cumulative sums, so the two operations are inverse. Relabeling is strictly increasing on the used alphabet. It preserves both kinds of comparison at every position and among all leaders, and sends letter $1$ to rank $1$. Thus all four counts can be performed on surjective words.

Fix $m$ and $j\ge1$. Letter $1$ is already present. To enforce the other $m-1$ labels, apply inclusion-exclusion over the labels in $\{2,\ldots,m\}$ required to be absent. When the retained alphabet has size $t$ and includes $1$, increasing relabeling to $[t]$ preserves the two comparison rules and the weight of each letter. Its available-alphabet count is $[x^nz^j]A_t=[x^nz^j]F_{t,1}$ regardless of which $t-1$ higher labels are retained. There are $\binom{m-1}{t-1}$ such sets, each with sign $(-1)^{m-t}$. For a word with $h$ missing higher labels the sum of its signs is $\sum_{k=0}^h(-1)^k\binom hk=\mathbf1_{h=0}$, so each surjective word contributes exactly once. The $j$ copies of $1$ leave at most $n-j$ positions for the other $m-1$ letters, so $m\le n-j+1$. Summing over $m$ gives the transfer expression

$$
C_{R,L}(n,j)=[x^nz^j]\sum_{m=1}^{n-j+1}\sum_{t=1}^{m}
(-1)^{m-t}\binom{m-1}{t-1}A_t.
$$

Equation (3) then gives (1). For fixed $m$ the signed sum of the $K_{R,L;t,j}$ vanishes below degree $m-1$, so the outer sum may also be taken over all $m\ge1$ with finite contributions to each coefficient. The unweighted sum of available-alphabet series already has divergent coefficient at $xz$, since each alphabet contains the word $(1)$.

### Consequences for minimum multiplicity and Conjecture 4.3

Strict runs with strict leaders force exactly one minimum. Every occurrence of the minimum starts a strict run, and strict leaders permit only one run with that leader. The strict-run, strict-leader part of (1) is therefore the total length enumeration in §4. With weak runs and strict leaders all ones are the initial block of the first run. On surjective words, deleting $j-1$ initial copies of $1$ preserves the support and the run-leader comparisons. Adding those copies back is the inverse. Thus $C_{W,S}(n,j)=C_{W,S}(n-j+1,1)$, which also follows from the $j$-independence of the third row of $K$.

For the first row, put $P_N^*(x)=\prod_{i=1}^{N}(1+x(1+x)^i)$, $N=t-1$. At a fixed degree $d$, write $u_N=[x^d]P_N^*(x)$ and let $b_M=\sum_{N=0}^{M}(-1)^{M-N}\binom MN u_N$. This is the fixed-$(d+1,1)$ packed count with $M+1$ distinct letters, so $b_M=0$ for $M>d$. Grouping words on $[N+1]$ by their exact support gives $u_N=\sum_{M=0}^{d}\binom NM b_M$, with binomials zero for $M>N$. Each weighted binomial sum satisfies
$\sum_{N\ge M}2^{-N-1}\binom NM=1$, by the power series for $(1-s)^{-M-1}$ at $s=1/2$. In particular the weighted average converges absolutely in each degree. It follows that
$$
\sum_{n\ge1} C_{S,S}(n,1)x^n
   = x\sum_{N\ge0}2^{-N-1}P_N^*(x).
$$
The empty-ranking convention adds $1$. The right-hand side of the printed Conjecture 4.3, without the prefactor $x$, therefore has the positive-length rankings indexed by length minus one. The discrepancy is already visible at degree $2$. The printed product average has coefficient $3$, while the two-competitor strict-run, strict-leader count is $1$, as in Table 2. The product average was already recorded by Paul D. Hanna as OEIS A338793. The run-leader calculation gives the shifted interpretation as a ranking count. [arXiv v1, §4 and Table 2](https://arxiv.org/pdf/2504.06466v1#page=14) · [Accepted manuscript, §4](https://adam-journal.eu/index.php/ADAM/article/download/1883/1715) · [OEIS A338793](https://oeis.org/A338793)

### Earlier results and scope of credit

- Barrese, Elder, Harris and Simpson already give full fixed-reduced-content enumeration for $(W,W)$ in Theorem 3.6 and $(S,W)$ in Theorem 5.1. Each is an earlier complete answer for its comparison choice after summing over positive compositions of $n$ with first part $j$. Explicitly, for $\mathbf a=(j,a_2,\ldots,a_m)$, sum over $0\le d_i\le a_i$ for $2\le i\le m$. Set $s_i=j-1+\sum_{r=2}^{i-1}d_r$. The summand is $\prod_{i=2}^m \binom{s_i}{a_i-d_i}$ for $(S,W)$ and $\prod_{i=2}^m [u^{a_i-d_i}](1-u)^{-s_i}$ for $(W,W)$. The latter equals the printed multiset coefficient $\binom{s_i+a_i-d_i-1}{a_i-d_i}$ for $s_i>0$. At $s_i=0$ the coefficient is $\mathbf1_{a_i=d_i}$, as required by the zero-slot insertion step. The $m=1$ empty summation over the tuple of choices has one term with product $1$. The explicit coefficient products above give a common derivation of the already determined two cases and the two strict-leader cases. [arXiv v1, Theorems 3.6 and 5.1](https://arxiv.org/pdf/2504.06466v1) · [Accepted manuscript](https://adam-journal.eu/index.php/ADAM/article/download/1883/1715)
- The earlier public manuscript *Run polynomials of strictly flattened Fubini rankings*, preserved in the repository of GitHub account xieboyan1, already gives the $(S,S)$ product, support inversion and length shift. In its finite-support theorem, set its run marker to $1$, let its number of nonminimum letters in the support be $m-1$, and let its number of available nonminimum letters be $t-1$. Its resulting sum is exactly the $(S,S)$ row of (1), since the minimum has multiplicity one. Its block proof uses right-to-left standardization and also retains the run count. This dossier supplies a proof by run leaders. [Pinned manuscript, §§2–3](https://github.com/xieboyan1/strictly-flattened-fubini-rankings/blob/3ea72b8faa21200ed178b328ed83138dc21c9416/paper/strictly-flattened-rankings.tex) · [Public priority record](https://github.com/the-omega-institute/trureturing/issues/37725#issuecomment-7316215271)
- The source paper's Theorem 4.2 gives the exact existence criterion $a_i\le i$ for fixed content in $(S,S)$, already forcing $a_1=1$. Section 5.2 gives a one-run count and a run bound for $(W,S)$. [Accepted manuscript, Theorem 4.2 and §5.2](https://adam-journal.eu/index.php/ADAM/article/download/1883/1715)
- Elder, Harris, Markman, Tahir and Verga count flattened parking words with multiset $[m]\cup\{1^{j-1}\}$ in §4, using weak runs and weak leaders. Through increasing relabeling this is the fixed content $(j,1,\ldots,1)$ of $(W,W)$. It leaves out contents with repeated higher ranks. For $j=1$ and all ranks distinct, all four choices reduce to ordinary flattened permutations, counted by the Bell number $B_{n-1}$. [On Flattened Parking Functions, §§2, 4–5](https://arxiv.org/abs/2210.14206v2) · [Baril and Ramírez, §3](https://arxiv.org/abs/2410.15434v1)
- Cerbai and Claesson's Caylerian polynomials enumerate descents and include prescribed ascent-set enumeration via Burge matrices. The same break set can occur with different leader orders. The packed words $132$ and $231$ have the same break set for both run conventions, while their leaders increase only in the first. Ellzey and Wachs's word-content series record letter multiplicities and (cyclic) descent statistics on Smirnov words, with adjacent equal letters excluded. The ordinary Cayley pattern-class insertion results apply to classes closed under taking packed subsequences. Every class here contains $132$, whose subsequence $32$ packs to $21$ and fails all four rules. [Caylerian Polynomials, Theorems 5.1, 5.3 and 8.2](https://arxiv.org/abs/2310.01270v2) · [Enumerative Aspects of Caylerian Polynomials](https://arxiv.org/abs/2411.08426v2) · [Ellzey and Wachs](https://arxiv.org/abs/1901.01591) · [Bean, Bell and Ollson](https://arxiv.org/abs/2505.08480v2)

## Falsifier

A competition ranking count that differed from (1) for any $1\le j\le n$ and any of the four comparison choices would falsify the formula. In particular, for two equal leaders the strict-run transition must admit a preceding singleton, while the weak-run transition must require a larger final entry. The one-letter alphabet tests both rules. It has one word of length $j$ in each convention except strict runs with strict leaders, which permit only $j=1$.

## Evidence

To enumerate directly, take each tuple in $[n]^n$ and sort its entries. Retain it exactly when every distinct value equals its first position in the sorted list, using positions numbered from one. In the original tuple, start a new run whenever an adjacent pair fails the designated comparison. Check the comparison between successive run leaders and tabulate by the number of ones.

Each row lists $j=1,\ldots,n$ in order, with $j=0$ for the empty ranking. For each positive length the omitted $j=0$ entry is zero.

| $n$ | $S,S$ | $S,W$ | $W,S$ | $W,W$ |
|---:|---|---|---|---|
| 0 | 1 | 1 | 1 | 1 |
| 1 | 1 | 1 | 1 | 1 |
| 2 | 1, 0 | 1, 1 | 1, 1 | 1, 1 |
| 3 | 3, 0, 0 | 3, 2, 1 | 3, 1, 1 | 3, 2, 1 |
| 4 | 9, 0, 0, 0 | 11, 7, 3, 1 | 12, 3, 1, 1 | 12, 8, 3, 1 |
| 5 | 35, 0, 0, 0, 0 | 49, 30, 14, 4, 1 | 55, 12, 3, 1, 1 | 58, 37, 16, 4, 1 |
| 6 | 157, 0, 0, 0, 0, 0 | 253, 151, 72, 24, 5, 1 | 281, 55, 12, 3, 1, 1 | 322, 198, 91, 27, 5, 1 |
| 7 | 799, 0, 0, 0, 0, 0, 0 | 1475, 864, 417, 150, 37, 6, 1 | 1590, 281, 55, 12, 3, 1, 1 | 2000, 1198, 567, 187, 41, 6, 1 |

Direct enumeration, the transfer series and the scalar products agree for every $j$ in all four conventions through length $7$, including the empty extension. The direct counts and the two fixed-content formulas agree on all positive compositions through length $6$.

Lean 4.35.0 replayed `Behs8.flattened_map` and `Behs8.finiteRows` with `lean -j 2 --stdin`. The first lemma checks that a map $f\colon\mathbb N\to\mathbb N$ with $f(a)<f(b)\iff a<b$ preserves the Boolean flattening predicate for either pair of comparisons. Its axiom closure is `{propext}`. The second theorem checks the direct-ranking rows for $0\le n\le4$ by kernel reduction and has empty axiom closure. The written proof establishes the all-length formula, surjective normalization and inclusion-exclusion.

## Triage

The written theorem proves the event registered on #37725 for every positive length and $1\le j\le n$. The candidate transfer and inclusion-exclusion expression preceded the two independent GPT-6 forecasts of its correctness. The registered finite-check seat and algebra seat each assigned probability $0.99$ to that event. The exact proof gives outcome $1$ and binary Brier loss $0.0001$ per seat. The four conventions form one answer to §6(8). [Planning issue](https://github.com/the-omega-institute/trureturing/issues/37725) · [Registered forecasts](https://github.com/the-omega-institute/trureturing/issues/37725#issuecomment-7315872087)

## ASSUMED-UNVERIFIED

Formal verification of the complete all-length identity remains open. The finite Lean check uses the empty-ranking extension at $n=0$. The literature comparison is bounded by the cited sources, so priority for the weak-run, strict-leader formula remains unverified.
