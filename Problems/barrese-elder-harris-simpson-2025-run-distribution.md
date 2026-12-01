---
slug: barrese-elder-harris-simpson-2025-run-distribution
bibkey: barrese2025enumerating
doi: 10.26493/2590-9770.1883.9e1
url: https://arxiv.org/abs/2504.06466v1
triage: theorem
motivation_gids:
  - D5/S1/Recurrence/Algebraic/KurkovNestedStirlingIdentity.result
---

# The run distribution of strictly flattened Fubini rankings

## Problem

Barrese, Elder, Harris and Simpson ask in §4.1 for formulas for $`s(n,k)`$ for every $`n,k\ge 1`$. Here $`s(n,k)`$ counts competition rankings of $`n`$ indexed competitors whose $`k`$ maximal contiguous strictly increasing runs have strictly increasing first entries. Equal adjacent ranks break a run. Table 2 gives the first ten length rows. [arXiv v1, §§1–2 and 4.1, Table 2](https://arxiv.org/pdf/2504.06466v1#page=14) · [Journal accepted manuscript, §§1–2 and 4.1, Table 2](https://adam-journal.eu/index.php/ADAM/article/download/1883/1715#page=19) · [Issue #37711](https://github.com/the-omega-institute/trureturing/issues/37711)

## Motivation

The distribution retains the number of runs, which is summed out in the length enumeration of Conjecture 4.3. Tracking strict suffix minima makes the admissible insertion counts depend on two statistics in addition to length. A second count cuts after the minima and weights nonempty block prefixes. The motivating frozen Kurkov identity concerns a different combinatorial sum. [Total-count issue #37567](https://github.com/the-omega-institute/trureturing/issues/37567)

## Gap

Theorem 4.2 of the source paper uses insertion of largest entries to construct a witness for an admissible multiplicity list. Enumerating by runs requires all admissible extensions, a unique inverse, and a run count that handles ties at each boundary. [arXiv v1, Theorem 4.2](https://arxiv.org/pdf/2504.06466v1) · [Accepted manuscript, Theorem 4.2](https://adam-journal.eu/index.php/ADAM/article/download/1883/1715)

The earlier public manuscript *Run polynomials of strictly flattened Fubini rankings* already gives the full distribution with a refinement by occupied ranks. GitHub account `xieboyan1` published the manuscript in the pinned commit dated 26 November 2026. Its fixed-alphabet factorization breaks ties from right to left, uses Claesson's block construction on the resulting permutation, and cuts after the right-to-left minima. The manuscript builds a product over candidate terminals, applies binomial inversion over ordered supports, and gives a recurrence for the run polynomials of successive length rows. The maximum-insertion argument below is a separate derivation of the all-run count. The block formula counts the same objects as the earlier product, with inclusion–exclusion applied after fixing the terminals. [Pinned manuscript](https://github.com/xieboyan1/strictly-flattened-fubini-rankings/blob/3ea72b8faa21200ed178b328ed83138dc21c9416/paper/strictly-flattened-rankings.tex) · [Commit](https://github.com/xieboyan1/strictly-flattened-fubini-rankings/commit/3ea72b8faa21200ed178b328ed83138dc21c9416) · [Issue attribution](https://github.com/the-omega-institute/trureturing/issues/37711#issuecomment-7316212654)

Nabawanda, Rakotondrajao and Bamunoba count runs for distinct-label flattened permutations in Theorems 12–13 and use suffix-minimum blocks in §4 and Theorem 19. Baril and Ramírez give the run generating function and a suffix-minimum refinement in Theorem 3.6 and Corollary 3.10. Mor and Fraenkel supply the historical Cayley permutation reference. Cerbai, Claesson, Ernst and Golab compare packed words and weak orders. Bean, Bell and Ollson encode repeated maxima by vertical insertion. Their pattern-class results require heredity, which fails here since $`132`$ belongs to this family and its subpattern $`21`$ does not. [Nabawanda et al.](https://arxiv.org/pdf/2007.03821v1) · [Baril and Ramírez](https://arxiv.org/pdf/2410.15434v1) · [Mor and Fraenkel](https://doi.org/10.1016/0012-365X(84)90136-5) · [Cerbai et al.](https://arxiv.org/pdf/2407.19583v1) · [Bean et al.](https://arxiv.org/pdf/2505.08480v2)

## Route

**Theorem.** The unique-parent construction and recurrence below compute $`s(n,k)`$ for every positive length and run count. The block coefficient formula gives a second count.

### Competition ranks and surjective words

An ordered list of nonempty tie groups of sizes $`a_1,\ldots,a_m`$ gives the occupied ranks $`r_i=1+\sum_{j<i}a_j`$. Under the competition rule, the first group occupies rank $`1`$, a group of size $`a_i`$ at rank $`r_i`$ consumes the places $`r_i,\ldots,r_i+a_i-1`$, and the next group starts at $`r_i+a_i`$. Given the tuple of actual ranks, replace each occupied rank by its index in their increasing list. The resulting word has support $`[m]=\{1,\ldots,m\}`$. Conversely, for a word $`w`$ with that support, count $`a_i=\#\{j:w_j=i\}`$ and replace every $`i`$ by $`1+\sum_{j<i}a_j`$. The replacement gives valid ranks in $`[n]`$, has strictly increasing values as $`i`$ increases, and gives back the original word under compression. Starting with a competition ranking, its tie groups determine the occupied ranks by the same formula, so expansion recovers the original tuple. The maps preserve positions, equalities, strict comparisons, run starts, and strict right-to-left minima. A surjective word on an initial interval is also called a Cayley permutation or a packed word in the order-preserving sense. [arXiv v1, §§1–2](https://arxiv.org/pdf/2504.06466v1#page=2) · [Accepted manuscript, §§1–2](https://adam-journal.eu/index.php/ADAM/article/download/1883/1715#page=2) · [Bean, Bell and Ollson, §1](https://arxiv.org/pdf/2505.08480v2)

In a nonempty word $`w=w_1\cdots w_n`$, call position $`i`$ a run start if $`i=1`$ or $`w_{i-1}\ge w_i`$. Call $`i`$ a strict suffix minimum if $`w_i<w_j`$ for every $`j>i`$. Thus $`i=n`$ is always a strict suffix minimum. Strict flattening is equivalent to the condition that every run start is a strict suffix minimum. In a strictly flattened word, the start of a run is smaller than its other entries and smaller than the starts, hence also the entries, of all later runs. Conversely, each start that is a strict suffix minimum is smaller than every subsequent start. In particular the first position is a strict suffix minimum. A nonempty strictly flattened surjective word therefore starts with its unique $`1`$. The only such word with support of size one is $`1`$.

### Insertion theorem

Fix a nonempty strictly flattened word $`v`$ with support $`[m]`$, $`h`$ strict suffix minima and $`k`$ run starts. Its extensions with support $`[m+1]`$ that delete to $`v`$ when every $`M=m+1`$ is removed are in bijection with three pieces of data.

- A subset of the $`k-1`$ gaps immediately before noninitial run starts of $`v`$.
- A subset of the $`h-k`$ gaps immediately before strict suffix minima of $`v`$ that are reached by a strict ascent.
- An integer $`t\in\{0,1,2\}`$ giving the number of final copies of $`M`$.

Put one $`M`$ in each selected gap and append $`t`$ copies at the end. Require that at least one copy of $`M`$ be added. If the subsets have sizes $`a,b`$ respectively, the child has length $`|v|+a+b+t`$, $`h+\mathbf1_{t>0}`$ strict suffix minima and $`k+b+\mathbf1_{t=2}`$ runs.

**Proof.** Consider a strictly flattened child of support $`[m+1]`$. Deletion of all maxima leaves a surjective word on $`[m]`$. Its initial entry survives because it is the unique $`1`$. Let consecutive surviving entries be $`A,B`$ with $`A\ge B`$. If they were adjacent in the child, $`B`$ was a run start. If separated, the immediate predecessor of $`B`$ in the child was $`M>B`$, so $`B`$ was again a run start. Its strict suffix minimum property survives deletion, as does that of the initial entry. The parent is therefore strictly flattened.

There is no initial insertion because the child starts with $`1`$. A nonempty internal block of deleted maxima lies between two surviving entries $`A,B`$. Its second copy, if present, would start a run and have the smaller $`B`$ to its right. Thus the block has just one copy. That copy makes $`B`$ a run start and hence a strict suffix minimum in the child and in the parent. The first copy in a terminal block is reached by a strict ascent from the last surviving entry. Each subsequent copy starts a run. Three or more terminal copies would give two run starts with value $`M`$, which violates strict flattening. This proves necessity of the data and shows that deletion recovers the parent, each selected gap by its position, and the terminal count. Equal surviving entries do not identify two gaps, since the recovering data are indexed by positions in the parent.

Conversely, any such insertion preserves the strict suffix minimum status of each old position in both directions. All its old comparisons to the right persist, and each new entry to its right is larger. In a selected interior gap, the edge $`A,B`$ is replaced by $`A<M`$ and $`M>B`$. Entry $`M`$ extends the current run and $`B`$ starts a run. An old cut persists at $`B`$ if $`A\ge B`$, including equality. A new cut is made at $`B`$ if $`A<B`$. Each of these starts is at a strict suffix minimum by the choice of gap. Unselected gaps keep their original comparison. At the end a first $`M`$ extends the last run, and a second $`M`$ starts a final singleton run, which is a strict suffix minimum. Among the new entries, precisely the last terminal copy, when present, is a strict suffix minimum. Every internal copy has a smaller old successor and a penultimate terminal copy has an equal successor. The child therefore satisfies strict flattening and has the asserted statistics. The two subsets and $`t`$ determine every position of the new label, proving the bijection. $`\square`$

Iterating deletion reaches $`1`$ because every step reduces the support by one. Every extension increases length, and every nonseed object has one parent and one insertion record. On actual rankings the same bijection keeps each surviving rank when removing the top tie group. In the forward direction it assigns the common rank $`|v|+1`$ to all new competitors and leaves the old ranks intact. Competitors are indexed by their positions in the resulting tuple, with surviving competitors retaining their relative order. For example, the word $`12`$ can yield $`13233`$ by selecting the ascending gap before $`2`$ and appending two copies of $`3`$. Its competition tuple is $`(1,3,2,3,3)`$, with runs $`13\mid23\mid3`$.

### Finite recurrence and boundary cases

Let $`A(n,h,k)`$ count the nonempty words by length, strict suffix minima and runs. Initialize $`A(1,1,1)=1`$ and every other entry to zero. Process parent lengths $`\ell=1,2,\ldots,N-1`$ to compute up to length $`N`$. From each $`A(\ell,h,k)`$ with $`1\le k\le h\le\ell`$, for all $`0\le a\le k-1`$, $`0\le b\le h-k`$, $`0\le t\le 2`$ with $`1\le d=a+b+t\le N-\ell`$, perform the update

```math
A(\ell+d,h+\mathbf1_{t>0},k+b+\mathbf1_{t=2})
\mathrel{+}=\binom{k-1}{a}\binom{h-k}{b} A(\ell,h,k).
```

Then $`s(n,k)=\sum_{h=k}^{n}A(n,h,k)`$ for $`1\le k\le n`$. This is triangular in length and values at lengths up to $`n`$ are independent of any chosen bound $`N\ge n`$. For input outside $`1\le k\le h\le n`$ set $`A(n,h,k)=0`$, including the entire row at $`n=0`$. For a convention including the empty ranking, set $`s(0,0)=1`$ and $`s(0,k)=0`$ for $`k\ne0`$. For positive lengths $`s(n,k)=0`$ if $`k\le0`$ or $`2k-1>n`$. Indeed, each nonfinal run has at least two entries. Otherwise its lone entry would be followed across a run boundary by a weakly smaller entry, contrary to the strict increase of the run starts. The bound is attained at length $`2k-1`$ by $`1,k,2,k,\ldots,k-1,k,k`$ for $`k\ge2`$. Appending consecutive new larger labels realizes every larger length at the same $`k`$. For $`k=1`$ the only ranking is $`1,2,\ldots,n`$.

For a single parent the polynomial for no terminal copy is

```math
(1+x)^{k-1}(1+ux)^{h-k}-1.
```

It leaves $`h`$ fixed. For a positive terminal count it is

```math
(x+ux^2)(1+x)^{k-1}(1+ux)^{h-k}.
```

It increases $`h`$ by one. Here $`x`$ marks the length increment and $`u`$ the run increment. The subtraction removes the unique empty choice. These are exactly the two weights in #37711. [Issue #37711](https://github.com/the-omega-institute/trureturing/issues/37711)

### A coefficient formula without maximum insertion

Fix a possible alphabet $`[m]`$ and a set $`B=\{1=b_1<b_2<\cdots<b_h\}\subseteq[m]`$ of strict suffix minimum values. Every strictly flattened word with these minima decomposes uniquely as

```math
1\,T_2 b_2\,T_3 b_3\cdots T_h b_h .
```

Each $`T_i`$ is a strictly increasing list of distinct values in $`\{b_i,\ldots,m\}`$ and may be empty. To prove this, cut immediately after each strict suffix minimum. No position in a $`T_i`$ starts a run, so $`T_i`$ is strictly increasing. If it were nonempty and its first value were smaller than $`b_i`$, this value would be smaller than both the remainder of $`T_i`$ and the suffix starting at $`b_i`$. It would itself be a strict suffix minimum, a contradiction. The last position is a minimum, so there is no leftover tail. Conversely, from any such lists, the displayed minima are strictly smaller than every later value. A position in $`T_i`$ has a later entry $`b_i`$ weakly below it and hence is never a strict suffix minimum. The entry after each $`b_{i-1}`$ is larger than $`b_{i-1}`$, and the only noninitial run starts are the $`b_i`$ immediately following nonempty $`T_i`$. The possibility of $`b_i`$ appearing in $`T_i`$ handles an equality at that boundary. Hence the run count is $`1+\#\{i:T_i\ne\varnothing\}`$. This extends the cut after suffix minima for ordinary flattened permutations, where the blocks have disjoint labels. [Nabawanda, Rakotondrajao and Bamunoba, §4 and Theorem 19](https://arxiv.org/pdf/2007.03821v1) · [Baril and Ramírez, Corollary 3.10](https://arxiv.org/pdf/2410.15434v1)

The letters in $`B`$ are already used. To force every other letter to appear, exclude any omitted set $`D\subseteq[m]\setminus B`$ and use inclusion–exclusion over $`D`$. Write $`c_i(D)=|\{b_i,\ldots,m\}\setminus D|`$. For $`n,k\ge1`$ this yields the finite formula

```math
s(n,k)=[x^n u^k]\sum_{m=1}^{n}\ \sum_{\substack{B\subseteq[m]\\1\in B}}
\ \sum_{D\subseteq[m]\setminus B}
(-1)^{|D|} x^{|B|}u
\prod_{\substack{b\in B\\b>1}}
\left(1+u\big((1+x)^{|\{b,\ldots,m\}\setminus D|}-1\big)\right).
```

The empty list contributes $`1`$ and all nonempty lists contribute $`u((1+x)^{c_i(D)}-1)`$. Each word with an unused set $`U\subseteq[m]\setminus B`$ has net weight $`\sum_{D\subseteq U}(-1)^{|D|}`$, which is $`1`$ if $`U=\varnothing`$ and $`0`$ otherwise. With full support, the choice of $`m`$ is uniquely the largest letter. Empty products are $`1`$. The expansion allows repeated labels in different lists, and surjectivity is enforced globally.

For comparison with the earlier product, let $`f_{n,k,r}`$ count rankings with $`r+1`$ occupied ranks and let

```math
P_j(x,u)=\prod_{i=1}^{j}\left(1+x\left[1+u((1+x)^i-1)\right]\right),\qquad P_0=1 .
```

On the alphabet $`\{1,\ldots,j+1\}`$ with unused letters allowed, hold the unique first letter $`1`$ fixed. Each possible later terminal has the choices absent, present alone, or present with a nonempty prefix. These choices give a factor of $`P_j`$, with $`i`$ the size of the available terminal interval. A packed suffix with $`r`$ distinct letters expands to exactly $`\binom{j}{r}`$ suffixes on this alphabet through the choice of its sorted support. Binomial inversion gives the manuscript's support-refined formula

```math
f_{n,k,r}=[x^{n-1}u^{k-1}]\sum_{j=0}^{r}(-1)^{r-j}\binom{r}{j}P_j(x,u).
```

Summing over $`0\le r\le n-1`$ gives $`s(n,k)`$. Here $`r`$ tracks occupied ranks after the first, whereas $`h`$ in the insertion recurrence counts strict suffix minima. [Pinned manuscript, “Counting by length, runs and support”](https://github.com/xieboyan1/strictly-flattened-fubini-rankings/blob/3ea72b8faa21200ed178b328ed83138dc21c9416/paper/strictly-flattened-rankings.tex)

### Length marginal

Issue #37567 concerns the marginal $`\sum_k s(n,k)`$ and the indexing of Conjecture 4.3. Set $`u=1`$, put $`q=1+x`$, and let $`F_h(x)=\sum_{n,k}A(n,h,k)x^n`$. The no-terminal transition yields $`q^{h-1}-1`$ and the terminal transition from layer $`h-1`$ yields $`(x+x^2)q^{h-2}=xq^{h-1}`$. Thus $`F_1=x`$, and $`(2-q^{h-1})F_h=xq^{h-1}F_{h-1}`$ for $`h\ge2`$. The positive-length total is

```math
\sum_{h\ge1}F_h(x)
=x\sum_{j\ge0}\frac{x^j q^{j(j+1)/2}}{\prod_{i=1}^{j}(2-q^i)}.
```

The unshifted sum on the right after removing the leading $`x`$ is the ordinary generating function $`G(x)`$ in OEIS A338793. The weighted product sum printed in Conjecture 4.3 is

```math
G(x)=\sum_{m\ge 0}2^{-m-1}\prod_{i=1}^{m}(1+xq^i).
```

This is the same series. Expand the product by subsets of indices $`1\le i_1<\cdots<i_j\le m`$ and sum the geometric weights over $`m\ge i_j`$, obtaining $`2^{-i_j}`$. Set $`g_a=i_a-i_{a-1}\ge1`$ with $`i_0=0`$. Then
$`\sum_a i_a=\sum_a (j-a+1)g_a`$ and $`i_j=\sum_a g_a`$, so the remaining gap sums give a factor $`q^r/(2-q^r)`$ for each $`r=1,\ldots,j`$. The $`j=0`$ term is $`1`$. At a fixed degree $`d`$, at most $`d`$ indices are selected and the coefficient of each product is bounded by a polynomial in $`m`$, ensuring absolute coefficientwise convergence of the original geometrically weighted sum. The coefficient of $`x^2`$ in $`G`$ is $`3`$, while $`s(2,1)=1`$ and all other positive run counts there are zero. With the empty ranking included, the corrected total is $`1+xG(x)`$. The variable $`u`$ answers the additional all-$`(n,k)`$ question and supplies the run distribution. [Issue #37567](https://github.com/the-omega-institute/trureturing/issues/37567) · [OEIS A338793](https://oeis.org/A338793/internal) · [arXiv v1, Conjecture 4.3](https://arxiv.org/pdf/2504.06466v1#page=14) · [Accepted manuscript, p. 18](https://adam-journal.eu/index.php/ADAM/article/download/1883/1715#page=18)

## Falsifier

An invalid old gap, a duplicate parent, an incorrect change of either statistic, or a mismatch with either transcription of Table 2 would falsify the registered transition. The first word $`1`$ has no interior gap. Appending one or two maximal entries gives $`12`$ or $`122`$. The latter is $`12\mid 2`$ with two runs and two strict suffix minima. A third copy would create $`12\mid 2\mid 2`$, whose tied leaders violate strict flattening. From $`122`$, insertion into the gap before the final $`2`$ gives $`1232`$ with the same two runs. The other $`2`$ is followed by an equal $`2`$ and is ineligible. From $`12`$, insertion before $`2`$ gives $`132`$, a new run at a formerly ascending gap. Thus at length three the unique one-run ranking is $`(1,2,3)`$ and the two two-run rankings are $`(1,2,2)`$ and $`(1,3,2)`$.

## Evidence

The two printed transcriptions, the insertion recurrence, direct enumeration of actual rankings, and the independent coefficient formula give the same entries. The direct enumeration takes every positive composition of $`n`$ as ordered tie-group sizes, permutes the corresponding multiset of occupied competition ranks without repetition, and tests whether the run-start values increase strictly. A prefix with a nonincreasing pair of run leaders can be discarded because extension does not change its existing leaders. Each ranked tuple occurs once because its ordered tie-group sizes and the placement of the resulting multiset are recoverable from the tuple. [arXiv v1, Table 2](https://arxiv.org/pdf/2504.06466v1#page=14) · [Accepted manuscript, Table 2](https://adam-journal.eu/index.php/ADAM/article/download/1883/1715#page=19)

| $`n`$ | $`k=1`$ | $`k=2`$ | $`k=3`$ | $`k=4`$ | $`k=5`$ | Row total |
|---:|---:|---:|---:|---:|---:|---:|
| 1 | 1 | 0 | 0 | 0 | 0 | 1 |
| 2 | 1 | 0 | 0 | 0 | 0 | 1 |
| 3 | 1 | 2 | 0 | 0 | 0 | 3 |
| 4 | 1 | 8 | 0 | 0 | 0 | 9 |
| 5 | 1 | 24 | 10 | 0 | 0 | 35 |
| 6 | 1 | 64 | 92 | 0 | 0 | 157 |
| 7 | 1 | 162 | 554 | 82 | 0 | 799 |
| 8 | 1 | 400 | 2772 | 1352 | 0 | 4525 |
| 9 | 1 | 976 | 12560 | 13656 | 938 | 28131 |
| 10 | 1 | 2368 | 53684 | 109672 | 24236 | 189961 |

Every feasible run count at lengths $`1,\ldots,10`$ is in the displayed rectangle. The PDF extraction and three counting methods agree in all 50 cells per edition, 100 source cells in total.

Independent reviewer `behsruns-source-proof` checked the written bijection, the finite recurrence, the coefficient formula and both source editions. A replay using Lean 4.35.0 with two threads checked the word-level admissibility equivalence, the two inverse identities for encoding and rendering under their respective gap conditions, and the changes in the two statistics. The recurrence's Lean table calculation is executable `#eval`. The ranking bijection, all-length cardinality transfer, inclusion–exclusion and series comparison are established by the written arguments.

## Triage

The registered maximum-insertion claim is **proved** for all $`n,k\ge1`$. The issue attributes the length-only insertion idea to an earlier search seat and the run-marked refinement to the coordinator. The total-count issue opened at 12:30:56 UTC on 1 December 2026. The run-marked proposal was public at 15:09:28 UTC, the marginal proof comment appeared at 15:12:11 UTC, and the preregistration appeared at 15:13:36 UTC. Both GPT-6 forecast seats assigned probability $`0.99`$ to the exact all-length transition. The verified outcome is $`1`$, giving binary Brier error $`(1-0.99)^2=0.0001`$ for each seat. The earlier public manuscript predates these project timestamps. [Total-count issue #37567](https://github.com/the-omega-institute/trureturing/issues/37567) · [Marginal proof comment](https://github.com/the-omega-institute/trureturing/issues/37567#issuecomment-7315517156) · [Run-marked proposal #37711](https://github.com/the-omega-institute/trureturing/issues/37711) · [Preregistration](https://github.com/the-omega-institute/trureturing/issues/37711#issuecomment-7315556262)

The length marginal and the index correction in Conjecture 4.3 belong to #37567. The odd maximal-run specialization and its second-order Eulerian identification belong to #37710. For example, the displayed Conjecture 4.4 left side at $`j=1`$ is $`s(3,0)`$, whereas the last nonzero entry is $`s(3,2)=2`$. The recurrence supplies that number and the entire row. The proof assumes strict ascents inside runs and strictly increasing run leaders throughout. [Conjecture 4.3 issue](https://github.com/the-omega-institute/trureturing/issues/37567) · [Conjecture 4.4 issue](https://github.com/the-omega-institute/trureturing/issues/37710) · [Accepted manuscript, §4.1](https://adam-journal.eu/index.php/ADAM/article/download/1883/1715#page=19)

## ASSUMED-UNVERIFIED

Priority for the exact run-marked insertion transition remains unverified. The reviewed search covered arXiv, Crossref, journal references and OEIS. OpenAlex quota exhaustion, a Google captcha and Crossref rate limits bounded its coverage. The pinned earlier manuscript establishes prior publication of the enumeration and block-product derivation. The edition comparison covers arXiv v1 and the public accepted manuscript. The source materials supply no separate typeset journal edition. [Publisher record](https://adam-journal.eu/index.php/ADAM/article/view/1883) · [Pinned manuscript](https://github.com/xieboyan1/strictly-flattened-fubini-rankings/blob/3ea72b8faa21200ed178b328ed83138dc21c9416/paper/strictly-flattened-rankings.tex)
