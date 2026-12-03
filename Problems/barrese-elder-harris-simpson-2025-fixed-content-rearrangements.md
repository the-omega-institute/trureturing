---
slug: barrese-elder-harris-simpson-2025-fixed-content-rearrangements
bibkey: barreseelderharrissimpson2026flatfubini
doi: 10.26493/2590-9770.1883.9e1
url: https://adam-journal.eu/index.php/ADAM/article/download/1883/1715
triage: theorem
motivation_gids:
  - D5/S1/Recurrence/FiniteTransferSeries.walks_resolvent
---

# Fixed-content rearrangements and joint run counts for flat Fubini rankings

## Problem

The authors pose the following question in Section 6, item (7).

> Fix a content that leads to a flattened Fubini ranking with runs of ascents. How many rearrangements of the entries will yield another type of flattened Fubini ranking? And does this problem become easier if we enumerate these by the number of runs?

The wording is identical in arXiv v1 (p. 18) and the accepted manuscript (p. 23). The introduction makes strict the default for each unspecified comparison. Section 2 defines runs as maximal contiguous subwords, compares their leading letters, and treats rankings as tuples. Thus the initial content is one admitting **strict leaders of strict-ascent runs**. Theorem 4.2 says that a positive reduced content $c=(c_1,\ldots,c_m)$ admits this class exactly when $c_i\le i$ for all $i$. For that reduced content the rank of letter $i$ is $\rho_i=1+\sum_{j<i}c_j$, so replacing ranks by the indices of their distinct values preserves every comparison and each run statistic. The formulas below apply to all contents, including those outside this eligibility condition. [arXiv v1, §§2–4 and §6](https://arxiv.org/pdf/2504.06466v1#page=18) · [Accepted manuscript, §§2–4 and §6](https://adam-journal.eu/index.php/ADAM/article/download/1883/1715#page=23)

Use subscripts with the leader condition first and the run condition second, where $S$ means strict and $W$ means weak. Write $C_{SS}, C_{WS}, C_{SW}, C_{WW}$ for the resulting sets of value words at a fixed content. In the source terminology these classes are respectively *flat runs*, *wflat runs*, *flat wruns*, and *wflat wruns*. A strict-ascent run continues at $x<y$ and a weak-ascent run continues at $x\le y$. Leaders satisfy $a<b$ in a strictly flattened word and $a\le b$ in a weakly flattened word. Let $s(w)$ and $d(w)$ be the numbers of strict and weak runs respectively. For a nonempty word they equal $1+\#\{i:w_i\ge w_{i+1}\}$ and $1+\#\{i:w_i>w_{i+1}\}$, so $s(w)-d(w)$ is the number of ties. Define both run counts to be zero on the empty word.

A value word has indexed positions. Two assignments of ranks to the $n$ indexed competitors yield different words if a rank differs at any position. To count permutations of **individually tagged occurrences** of a fixed input tuple, forget the tags only after choosing the permutation. Each value word has exactly $\prod_i c_i!$ preimages, since the $c_i$ source occurrences of each value can be assigned to that value's target positions independently. Thus the same factor multiplies every coefficient and every class difference, with run tests applied to values. Testing the tags as tie breakers defines a different statistic.

The wording “another type” supplies neither a set subtraction nor an exclusivity convention. The paper's class symbols count membership inclusively. The three natural target counts are the inclusive counts in $C_{WS}, C_{SW}, C_{WW}$, and the corresponding counts newly admitted relative to $C_{SS}$ are furnished below. If the starting point is a specified baseline word $w_0$ and “rearrangement” excludes returning that word, subtract just $u^{s(w_0)}v^{d(w_0)}$ from each inclusive target polynomial. [arXiv v1, §2](https://arxiv.org/pdf/2504.06466v1#page=4) · [Accepted manuscript, §2](https://adam-journal.eu/index.php/ADAM/article/download/1883/1715#page=5)

[Source citation](../Library/PermutationPatterns/barreseelderharrissimpson2026flatfubini.md) · [Planning issue #37742](https://github.com/the-omega-institute/trureturing/issues/37742)

## Motivation

The frozen declaration `D5/S1/Recurrence/FiniteTransferSeries.walks_resolvent` expresses scalar observations of powers of a fixed rational matrix as a formal resolvent. Its univariate matrix-pencil identity motivates summing over paths whose edges are maximal runs. Here each edge carries a multivariate row inventory and two run statistics. The coefficientwise argument below establishes the requisite extension directly.

## Gap

Theorems 3.6 and 5.1 of the source already give the unmarked fixed-content totals for weak leaders. An earlier public manuscript gives the strict-baseline run marginal. The outstanding target is a count into all other flattening classes and a common joint refinement enabling subtraction at fixed run counts. Item (7) asks this for content admitting the strict baseline. The result below gives the inclusive target counts, baseline differences and disjoint membership counts, including a correction to the source's Figure 1.

### Prior results and scope of credit

- Packed value words are Cayley permutations. The same bijection can be described by sending a word $w$ to the ordered set partition whose block $i$ contains the indexed positions carrying its $i$-th distinct value. This is the classical Cayley/Fubini setting. The Mor–Fraenkel citation and its bibliographic year, 1984, are verified. The publisher full text was unavailable on the routes checked, so the description of this classical correspondence is grounded in the later full-text sources below. [Mor and Fraenkel, *Cayley permutations*](https://doi.org/10.1016/0012-365X(84)90136-5) · [Cerbai and Claesson, *Caylerian polynomials*, §2](https://arxiv.org/pdf/2310.01270v2)
- Cerbai and Claesson's weak and strict Caylerian polynomials in §5 of *Caylerian polynomials* record $\#\{\ge\}$ and $\#\{>\}$ over unrestricted Cayley words, so for positive length their one-variable distributions are the corresponding **unrestricted** run marginals after a factor of the run variable. The two-sided Caylerian polynomials in §6 use row and column counts of Burge matrices, equivalently maximum-letter statistics of two related words with the stated transformations. Their Theorem 8.2 fixes row sums to encode containment of one ascent set in a prescribed set, with binary matrices for the weak-ascent condition. Here content fixes column sums in an ascending-row representation and maximality and leader comparisons impose additional tests between adjacent rows. The two exponents are computed on the same value word. The companion *Enumerative aspects* develops Caylerian counting, species and prescribed-ascent refinements. The scope of those refinements differs from the four flattened, fixed-content joint distributions. [Cerbai and Claesson, §§5–6 and 8](https://arxiv.org/pdf/2310.01270v2) · [*Enumerative aspects*, v1 (2024)](https://arxiv.org/pdf/2411.08426v1)
- When all $c_i=1$, the four classes coincide, $s=d$, and each polynomial is $\sum_k f_{n,k}(uv)^k$, with $f_{n,k}$ the run distribution of Nabawanda, Rakotondrajao and Bamunoba, Theorems 1 and 13. When $c=(r+1,1,\ldots,1)$ on $m$ letters, the $C_{WW}$ weak-run marginal $F_{WW}(c;1,v)$ is the $r$-ones-insertion flattened parking-function distribution of Elder, Harris, Markman, Tahir and Verga, via increasing relabelling between compressed letters and Fubini ranks. Their definition and §§4.1–4.2, including Theorems 24 and 29, apply to this content family. [*Run Distribution Over Flattened Partitions*](https://arxiv.org/pdf/2007.03821v1) · [*On Flattened Parking Functions*](https://arxiv.org/pdf/2210.14206v2)
- Bean, Bell and Ollson develop a slot insertion encoding and automata for pattern-avoiding Cayley classes in a preprint posted after BEHS v1. This is a related computational framework. The present transfer weighs actual maximal rows and retains the two run counts at fixed content. The checked sources establish the precedents above and the points of overlap. An exhaustive priority claim is outside the evidence. [*The Insertion Encoding of Cayley Permutations*](https://arxiv.org/pdf/2505.08480v1)
- The earlier public manuscript *Run polynomials of strictly flattened Fubini rankings*, preserved in the repository of GitHub account `xieboyan1` at commit `3ea72b8faa21200ed178b328ed83138dc21c9416`, gives the fixed-content strict-run polynomial $H_c(t)$ in its section “The run polynomial of a fixed content”, where the exponent is the number of strict runs after the first. Thus for eligible content $F_{SS}(c;u,1)=uH_c(u)$. Its recurrence, length enumeration and fixed-content strict-run support also settle other source questions. The manuscript leaves author names blank. The joint distribution, mixed-class counts and exclusive membership formulas below concern additional statistics. [Pinned manuscript](https://github.com/xieboyan1/strictly-flattened-fubini-rankings/blob/3ea72b8faa21200ed178b328ed83138dc21c9416/paper/strictly-flattened-rankings.tex) · [Public attribution on issue #37742](https://github.com/the-omega-institute/trureturing/issues/37742#issuecomment-7316216077)

## Route

### Transfer formula

Fix an ordered alphabet $1,\ldots,m$. In the formula below $L^R$ is the column indexed by the leader $a$ and $\mathbf{1}$ is the all-ones column. Work in $\mathbb Z[u,v][[X_1,\ldots,X_m]]$. A row represents one nonempty run of the chosen kind, written in sorted order, with first letter $a$ and last letter its maximum. For strict and weak rows respectively define the inventories

$$
 L^S_a=X_a\prod_{i>a}(1+X_i),\qquad
 L^W_a=\frac{X_a}{1-uX_a}\prod_{i>a}\left(1+\frac{X_i}{1-uX_i}\right).
$$

For a weak row using a letter $i$ exactly $r>0$ times, its contribution is $X_i^r u^{r-1}$ because that letter occupies one interval of the sorted row. Thus $L^W$ tracks only its internal ties. In either inventory write $L_a^{R,\le b}$ and $L_a^{R,<b}$ for the restrictions on the maximum. Implement them by excluding factors for letters above or at the cutoff as appropriate, setting the inventory to zero if $a$ is excluded. A formal denominator is expanded as a geometric series in $X_i$.

For the leader convention $\ell$ put $I_S(a,b)=\mathbf1_{a<b}$ and $I_W(a,b)=\mathbf1_{a\le b}$. A transition from leader $a$ to leader $b$ charges the outgoing row.

$$
\begin{aligned}
 T^{\ell S}_{ab}
 &= I_\ell(a,b)u
 \left(L_a^{S,\le b}-L_a^{S,<b}
       +v(L_a^S-L_a^{S,\le b})\right),\\
 T^{\ell W}_{ab}
 &= I_\ell(a,b)uv\left(L_a^W-L_a^{W,\le b}\right).
\end{aligned}
$$

The entry cases, with $M$ the outgoing maximum, are as follows.

| Comparison | Strict-ascent rows | Weak-ascent rows |
|---|---|---|
| $M<b$ | continuation, so prohibited as a cut | continuation, so prohibited as a cut |
| $M=b$ | boundary factor $u$ | continuation, with factor $u$ already charged in the weak-row inventory |
| $M>b$ | boundary factor $uv$ | boundary factor $uv$ |

For $X^c=\prod_iX_i^{c_i}$ and $|c|=\sum_i c_i>0$, the complete inclusive distribution is

$$
 \boxed{F_{\ell R}(c;u,v)
   =[X^c]\;uv\,\mathbf1^{\mathsf T}(I-T^{\ell R})^{-1}L^R.}
$$

In particular $[u^pv^q]F_{\ell R}$ counts words in $C_{\ell R}$ with $(s,d)=(p,q)$, and $F_{\ell R}(c;1,1)$ counts the whole class. For the paper's one-run-parameter convention use $F_{\ell S}(c;u,1)$ or $F_{\ell W}(c;1,v)$. The common domain for class subtraction retains both variables until after the subtraction. For $c=0$ all four polynomials equal $1$ by the empty-word convention. Equivalently add $1$ to the displayed series before coefficient extraction.

**Proof.** For a specified run kind, splitting at all its breaks determines the run sequence uniquely. Each row is recovered uniquely from its vector of letter counts. Conversely, concatenate a sequence of such rows. The outgoing maximum and following leader give exactly the stated boundary comparison, so all cuts are true breaks and the rows are the maximal runs. The leader mask is necessary and sufficient for flattening. Each word starts with one run of each kind. A strict-ascent row contributes no internal cuts of either kind, while a weak-ascent row may contain internal strict cuts exactly at its ties. Every boundary contributes the factors in the table. Hence each word occurs with weight exactly $X^cu^{s(w)}v^{d(w)}$. Expansion of $(I-T)^{-1}=\sum_{k\ge 0}T^k$ chooses any number of transitions, with $L^R$ supplying the last row. Every monomial in a transfer entry or the final row has positive total $X$-degree. A coefficient of total degree $n>0$ therefore needs only the powers $T^0,\ldots,T^{n-1}$. This also justifies evaluating at $u=1$ or $v=1$ after coefficient extraction. All row multiplicities can be bounded by the remaining content, so a depleted letter cannot occur or serve as the leader. Zero multiplicities can be omitted and the remaining alphabet compressed in order, with no change in any coefficient.

For an integer-only computation, let $G(c,a)$ count nonempty words of remaining content $c$ with first row leader $a$, omitting the initial $uv$. Sum over admissible row count vectors $r\le c$ of minimum $a$ and maximum $M$. For a strict row impose $r_i\le1$ and take $t=0$. For a weak row take $t=\sum_{i:r_i>0}(r_i-1)$. A row with $r=c$ contributes $u^t$. Otherwise, for each $b$ with $(c-r)_b>0$, apply the leader and cut conditions and contribute $u^{t+1}v^{[M>b]}G(c-r,b)$. The result is $uv\sum_{a:c_a>0}G(c,a)$ for nonempty $c$. Each recursive step lowers the remaining length. This gives a finite computation for any requested pair of run counts, and setting $u=v=1$ gives the total with the same states and unweighted transitions. For the polynomial $F_{\mathrm{all}}$ of all fixed-content words use either run kind throughout and set the leader mask to one for every pair, retaining the genuine-cut condition. The same recurrence then counts all rearrangements.

### Inclusion, overlap, and exclusive counts

Weak-run leaders occur as a subsequence of the strict-run leaders. Relaxing a leader comparison or passing to that subsequence proves

$$
 C_{SS}\subseteq C_{WS}\subseteq C_{WW},\qquad
 C_{SS}\subseteq C_{SW}\subseteq C_{WW}.
$$

For each of the three targets $E$, the newly admitted distribution is $F_E-F_{SS}$. If “another type” means any target outside the baseline, the distribution is $F_{WW}-F_{SS}$.

For exclusive membership among the two mixed classes, write $J=C_{WS}\cap C_{SW}$ and $F_J$ for its distribution. Figure 1 in the accepted manuscript labels the intersection as $C_{SS}$. At eligible reduced content $(1,2,1)$, the rank word $(1,4,2,2)$ has strict runs $(1,4)\mid(2)\mid(2)$ and weak runs $(1,4)\mid(2,2)$. The leader lists are $(1,2,2)$ and $(1,2)$. This word belongs to $J\setminus C_{SS}$ and contributes $u^3v^2$. [Accepted manuscript, p. 6, Figure 1](https://adam-journal.eu/index.php/ADAM/article/download/1883/1715#page=6)

Compute $F_J$ with the weak-row inventories and the mask $a<b$. On an edge to leader $b$, keep the usual strict descent $M>b$ and require every letter $i>b$ to occur at most once in the outgoing row. More explicitly, set

$$
 H_{a,b}
  =\frac{X_a}{1-uX_a}
     \prod_{a<i\le b}\left(1+\frac{X_i}{1-uX_i}\right)
     \prod_{i>b}(1+X_i) \qquad(a<b).
$$

Take $T^J_{ab}=\mathbf1_{a<b}uv(H_{a,b}-H_{a,b}^{\le b})$, interpreted as zero when $a\ge b$. The restriction $H_{a,b}^{\le b}$ retains only rows with maximum at most $b$. Use $L^W$ as the terminal column and the same coefficient formula. Within a weak row the strict heads are the initial leader and the second and later occurrences of each repeated letter, listed in order. They are weakly increasing within each row. Their comparison with the next weak-row leader is satisfied precisely when every repeated letter in the outgoing row is at most $b$, since the outgoing initial leader already satisfies $a<b$. Equality at $i=b$ is permitted here because this extra condition is weak flatness for strict runs. No following leader constrains the last row. These local tests prove the intersection formula.

The disjoint portions of the broadest class have distributions

$$
 F_{SS},\qquad F_J-F_{SS},\qquad
 F_{WS}-F_J,\qquad F_{SW}-F_J,\qquad
 F_{WW}-F_{WS}-F_{SW}+F_J
$$

for the baseline, both mixed outside the baseline, only $C_{WS}$ among the mixed classes, only $C_{SW}$ among them, and neither mixed class inside $C_{WW}$, respectively. The remaining words have distribution $F_{\mathrm{all}}-F_{WW}$. Coefficientwise the overlap is a count of common **words** of a given bidegree, so it is computed before taking a histogram difference.

### Theorems 3.6 and 5.1

For nonempty reduced content $c$, let $0\le j_i\le c_i$ for $2\le i\le m$ and $h_i=c_1+\sum_{2\le t<i}j_t-1$. The two printed unmarked totals, with the zero-gap interpretation made explicit, are

$$
\begin{aligned}
 F_{WW}(c;1,1)
 &=\sum_{j_2=0}^{c_2}\cdots\sum_{j_m=0}^{c_m}
   \prod_{i=2}^m B(h_i,c_i-j_i)
 &&\text{(Theorem 3.6)},\\
 F_{WS}(c;1,1)
 &=\sum_{j_2=0}^{c_2}\cdots\sum_{j_m=0}^{c_m}
   \prod_{i=2}^m \binom{h_i}{c_i-j_i}
 &&\text{(Theorem 5.1)} .
\end{aligned}
$$

Here $B(h,r)=[z^r](1-z)^{-h}$, or $\binom{h+r-1}{r}$ for $h>0$, with $B(0,0)=1$ and $B(0,r>0)=0$. This gives the intended one choice to append all copies in a zero-gap step, where the printed binomial has top $-1$ and bottom $0$. The ordinary binomial is zero when $r>h$. For $m=1$ the product and indexed sum give one word in each of these two weak-leader classes. Theorem 3.6 and Theorem 5.1 already give two of the inclusive totals in question (7). The transfer formula additionally gives the strictly flattened weak-run total and the joint coefficients of all four classes. [arXiv v1, Theorems 3.6 and 5.1](https://arxiv.org/pdf/2504.06466v1) · [Accepted manuscript, pp. 8–9 and 20](https://adam-journal.eu/index.php/ADAM/article/download/1883/1715)

To see exact agreement, a word is weakly flattened for the chosen runs precisely when each leader is a weak suffix minimum (at most every letter to its right). In a flattened word, each later letter is at least its run leader, which is at least an earlier leader. In the reverse direction, the suffix-minimum property orders the leaders. Insert the new largest letter $i$ into a word on smaller letters. An interior block is allowed just before a weak suffix minimum, excluding the first position. It creates a boundary into that minimum, and the insertion from the left is an ascent. Multiple copies may share such a gap for weak runs. For strict runs a second consecutive new copy would start a leader $i$ before the following lower leader, so each interior gap holds at most one. A terminal block is arbitrary and creates no leader-order violation. Deleting the new largest letter preserves weak flattening because any retained letter starting a run after deletion is either first or already started a run before deletion. Thus this insertion/deletion is bijective. The initial $c_1$ letters are all weak suffix minima. Inserting the new largest letter preserves the old suffix minima, and the only new suffix minima are the terminal copies, whose number is $j_i$. This gives exactly $h_i$ usable interior gaps and the two stars-and-bars or binomial factors. The proof shows why the unmarked totals agree at every content.

## Falsifier

A single eligible content and a bidegree where the direct count of value words differs from the transfer coefficient would refute the proposed formula. A false maximal cut, an uncharged tie, a double-counted row decomposition or a word incorrectly admitted by the leader test would invalidate the proof. The exclusive counts require the intersection on actual words. The admissible-content example $(1,2,1)$ tests the source's stronger intersection claim and $(1,2,1,2)$ distinguishes all of the disjoint portions.

## Evidence

### Exact tables

All entries count value words. The two components of the exponent are strict runs and weak runs. The all-zero row includes the empty word by convention. The row $(1,0,2,0,1)$ illustrates zero multiplicities on a general alphabet and compresses to $(1,2,1)$. The rows $(2,2)$ and $(0,2,0)$ exhibit contents with no strict baseline.

| Content | $F_{SS}$ | $F_{WS}$ | $F_{SW}$ | $F_{WW}$ | $F_J$ |
|---|---|---|---|---|---|
| $(1,)$ | $uv$ | $uv$ | $uv$ | $uv$ | $uv$ |
| $(1,2)$ | $u^{2}v$ | $u^{2}v$ | $u^{2}v$ | $u^{2}v$ | $u^{2}v$ |
| $(1,2,1)$ | $u^{2}v+u^{2}v^{2}$ | $u^{2}v+u^{2}v^{2}+u^{3}v^{2}$ | $u^{2}v+u^{2}v^{2}+u^{3}v^{2}$ | $u^{2}v+u^{2}v^{2}+u^{3}v^{2}$ | $u^{2}v+u^{2}v^{2}+u^{3}v^{2}$ |
| $(1,1,2)$ | $u^{2}v+u^{2}v^{2}$ | $u^{2}v+u^{2}v^{2}$ | $u^{2}v+u^{2}v^{2}+u^{3}v^{2}$ | $u^{2}v+u^{2}v^{2}+u^{3}v^{2}$ | $u^{2}v+u^{2}v^{2}$ |
| $(1,2,2)$ | $u^{2}v^{2}+u^{3}v$ | $u^{2}v^{2}+u^{3}v+u^{3}v^{2}+u^{3}v^{3}$ | $u^{2}v^{2}+u^{3}v+2u^{3}v^{2}+u^{4}v^{2}$ | $u^{2}v^{2}+u^{3}v+2u^{3}v^{2}+u^{3}v^{3}+u^{4}v^{2}$ | $u^{2}v^{2}+u^{3}v+u^{3}v^{2}$ |
| $(1,2,1,2)$ | $2u^{2}v^{2}+u^{3}v+2u^{3}v^{2}+u^{3}v^{3}$ | $2u^{2}v^{2}+u^{3}v+4u^{3}v^{2}+6u^{3}v^{3}+u^{4}v^{2}+u^{4}v^{3}$ | $2u^{2}v^{2}+u^{3}v+6u^{3}v^{2}+u^{3}v^{3}+4u^{4}v^{2}+u^{4}v^{3}$ | $2u^{2}v^{2}+u^{3}v+6u^{3}v^{2}+6u^{3}v^{3}+4u^{4}v^{2}+3u^{4}v^{3}$ | $2u^{2}v^{2}+u^{3}v+4u^{3}v^{2}+u^{3}v^{3}+u^{4}v^{2}+u^{4}v^{3}$ |
| $(1,1,1,1)$ | $uv+4u^{2}v^{2}$ | $uv+4u^{2}v^{2}$ | $uv+4u^{2}v^{2}$ | $uv+4u^{2}v^{2}$ | $uv+4u^{2}v^{2}$ |
| $(2,2)$ | $0$ | $u^{2}v^{2}+u^{3}v$ | $u^{3}v$ | $u^{2}v^{2}+u^{3}v+u^{3}v^{2}$ | $u^{3}v$ |
| $(1,0,2,0,1)$ | $u^{2}v+u^{2}v^{2}$ | $u^{2}v+u^{2}v^{2}+u^{3}v^{2}$ | $u^{2}v+u^{2}v^{2}+u^{3}v^{2}$ | $u^{2}v+u^{2}v^{2}+u^{3}v^{2}$ | $u^{2}v+u^{2}v^{2}+u^{3}v^{2}$ |
| $(0,2,0)$ | $0$ | $u^{2}v$ | $u^{2}v$ | $u^{2}v$ | $u^{2}v$ |
| $(0,0)$ | $1$ | $1$ | $1$ | $1$ | $1$ |

For $(1,2,1,2)$ the Fubini values are $(1,2,4,5)$, with multiplicities as in the content. The inclusive totals in the displayed column order are $(6,15,15,22,10)$, out of $180$ words. The three newly admitted totals are $(9,9,16)$. The following polynomials give the distributions in target order $WS,SW,WW$.

$$
\begin{aligned}
 &2u^3v^2+5u^3v^3+u^4v^2+u^4v^3,\\
 &4u^3v^2+4u^4v^2+u^4v^3,\\
 &4u^3v^2+5u^3v^3+4u^4v^2+3u^4v^3 .
\end{aligned}
$$

The table gives the disjoint membership counts at each bidegree. Bidegrees omitted from the table have zero count in all columns.

| $(s,d)$ | Baseline | Both mixed outside baseline | $C_{WS}$ only among mixed | $C_{SW}$ only among mixed | $C_{WW}$ only | Outside $C_{WW}$ |
|---|---:|---:|---:|---:|---:|---:|
| $(2,2)$ | 2 | 0 | 0 | 0 | 0 | 2 |
| $(3,1)$ | 1 | 0 | 0 | 0 | 0 | 0 |
| $(3,2)$ | 2 | 2 | 0 | 2 | 0 | 8 |
| $(3,3)$ | 1 | 0 | 5 | 0 | 0 | 32 |
| $(4,2)$ | 0 | 1 | 0 | 3 | 0 | 7 |
| $(4,3)$ | 0 | 1 | 0 | 0 | 2 | 41 |
| $(4,4)$ | 0 | 0 | 0 | 0 | 0 | 38 |
| $(5,3)$ | 0 | 0 | 0 | 0 | 0 | 11 |
| $(5,4)$ | 0 | 0 | 0 | 0 | 0 | 14 |
| $(5,5)$ | 0 | 0 | 0 | 0 | 0 | 4 |
| $(6,4)$ | 0 | 0 | 0 | 0 | 0 | 1 |
| Total | 6 | 4 | 5 | 5 | 2 | 158 |

For $(1,2,1)$ the three rank tuples in $C_{WW}$ are $(1,2,2,4)$, $(1,2,4,2)$, and $(1,4,2,2)$. All three belong to both mixed classes. The first two form the strict baseline. Counting permutations of input positions gives twice these counts for $(1,2,1)$ and four times the displayed counts for $(1,2,1,2)$.

### Verification and prediction settlement

The independent finite method generates each literal multiset word once by choosing one available next value and lowering its multiplicity. It scans adjacent **letters** for each break set, then tests the two **leader** lists directly. The separate coefficient calculation enumerates sorted row vectors using the residual recurrence, including the local repeat constraint for $J$. The two methods agree at every bidegree for all 127 positive reduced contents of total length one through seven (52,609 value words), and for the displayed zero-multiplicity examples. On that sweep the unmarked $C_{WW}$ and $C_{WS}$ counts also match the two published insertion formulas, and existence for $C_{SS}$ matches Theorem 4.2. For each displayed content the direct method also verifies the tagged-occurrence fiber factor by enumerating permutations of indexed input slots.

The independent verification used Python 3.14.3 for the exhaustive comparison and Lean 4.35.0 with `lean -j 2 --stdin`. Both replays exited zero. Lean checked the sublist relation and its two leader-order implications, the cut-count identity, the displayed inclusive tables by kernel reduction, and the accepted Figure 1 counterexample. The universal transfer and insertion identities are proved above by bijections. The finite Lean checks cover the explicitly encoded statements. The reported axiom closures contain only `propext` and, for the cut-count identity, `Quot.sound`. The Figure 1 counterexample has an empty axiom closure.

The registered event is the fixed-content transfer identity in all four conventions on every eligible content, together with the broadest-minus-strictest difference. The candidate was public before the two forecasts. The preregistration deadline is 7 December 2026 at 12:00 UTC. The proof of the identity and the class inclusions settles the exact event true (outcome 1). Under the registered binary Brier rule $(p-1)^2$, the forecast probabilities 0.95 and 0.93 have losses 0.0025 and 0.0049 respectively. [Preregistration, 1 December 2026 at 15:36:01 UTC](https://github.com/the-omega-institute/trureturing/issues/37742#issuecomment-7316188675)

## Triage

Theorem. The combinatorial proof settles Section 6, question (7) for every content in its original domain, and extends the enumeration to all nonnegative finite contents. The same formulas give all four joint run distributions, the three inclusive target totals and the three class differences. The joint refinement also supplies disjoint mixed-class profiles. The finite replay and source comparison support the written proof.

## ASSUMED-UNVERIFIED

The general multivariate transfer, the intersection inventory and agreement with the printed insertion counts are established by the written bijections. Their full universally quantified formalization in the repository's Lean library remains open. The independent Lean input proves the listed sublist and cut-count facts and finite tables. The literature comparison is bounded to the cited sources, with the Mor–Fraenkel publisher full text unavailable on the checked routes. Global priority for the joint refinement remains unverified.
