---
slug: shibata-et-al-ternary-cartesian-square-avoidance
bibkey: shibatamienokopplinenaga2026squarefreeness
doi: null
url: https://arxiv.org/abs/2607.00674v2
triage: theorem
motivation_gids:
  - D5/S1/Words/ThueMorseDyadic.dyadic_block
---

# Ternary Cartesian-tree square avoidance at half-length three

## Problem

Hiroki Shibata, Takuya Mieno, Dominik Köppl and Shunsuke Inenaga,
*Relaxation of Square-Freeness*, arXiv:2607.00674v2, mark the
Cartesian-Tree Equivalence cell $(\sigma,\ell)=(3,3)$ with a question mark
in Table 1 and with a waved $\infty$ in Table 2. The Table 2 caption
identifies the waved entries as conjectural. Section 2 defines the threshold
$\ell$ in terms of total length at least $2\ell$. Table 1 credits Park et
al. [8] for Cartesian-tree equivalence. Their definition takes the
leftmost minimum as the root and recurses on the two sides. Compare the
resulting ordered, unlabeled trees. [Tables 1 and 2](https://arxiv.org/pdf/2607.00674v2) · [Park et al., Section 2](https://doi.org/10.4230/LIPIcs.CPM.2019.16) · [Shared Library note](../Library/Automata/shibatamienokopplinenaga2026squarefreeness.md)

**Theorem.** On the ordered alphabet $\Sigma=\{0<1<2\}$, there exists a
one-sided infinite word $w:\mathbb N\to\Sigma$ such that

$$
\forall i,h\in\mathbb N,\quad h\ge3\ \Longrightarrow\
\operatorname{CT}(w[i:i+h])\ne\operatorname{CT}(w[i+h:i+2h]).
$$

Here $w[u:v]$ is the half-open factor starting at $u$ and ending before
$v$. The stronger assertion holds for $w=f(s)$ for **every** infinite
square-free ternary word $s$, using the injective code defined in
`D5/S1/Words/Cartesian/TernarySquareFreeCode.lean`.

$$
f(0)=000101,\qquad f(1)=000221,\qquad f(2)=022211.
$$

Each $f(a)$ is a function on the six offsets $0,\ldots,5$. The pairs
of values at offsets one and three are $(0,1)$, $(0,2)$ and $(2,2)$,
respectively, which proves injectivity. The morphism concatenates the
codewords, so $w_i$ is the value at offset $i\bmod 6$ in
$f(s_{\lfloor i/6\rfloor})$.
Square-freeness of $s$ means

$$
\forall n,k\in\mathbb N,\quad k>0\ \Longrightarrow\
\exists j<k,\quad s_{n+j}\ne s_{n+k+j}.
$$

## Motivation

Issue #36941 preregistered the stronger event that some injective uniform
ternary code with width $q\in\{2,3,4,5,6\}$ works for every infinite
square-free ternary source. The two independent pre-search probabilities
for that event were $0.05$ and $0.20$. The event is true at width six, so
the respective binary Brier losses are $0.9025$ and $0.6400$.
[Issue #36941](https://github.com/the-omega-institute/trureturing/issues/36941) · [Preregistration](https://github.com/the-omega-institute/trureturing/issues/36941#issuecomment-7296516630) · [Forecast settlement](https://github.com/the-omega-institute/trureturing/issues/36941#issuecomment-7296740171)

## Gap

Different ternary factors can have the same tree, so ordinary
square-freeness does not directly exclude a Cartesian-tree square. The
code must make enough information recoverable from the trees to force a
source square, including when the starts lie inside codewords.

## Route

### Fingerprints from equal trees

For a length-$n$ window of $w$ starting at $i$, let $F(w,i,n)$ be the
fingerprint whose bit at $(u,v)$, for $0\le u<v<n$, is

$$
\bigwedge_{u\le k<v} \bigl(w_{i+v}<w_{i+k}\bigr).
$$

The bit says that $v$ is the leftmost minimum of the closed interval
of offsets $[u,v]$. The strings below list the bits by increasing $v$,
then increasing $u$, with true written as `1` and false as `0`.
This flattens Lean's `signature` rows, whose first row is empty.

To read a bit from the ordered tree, recurse if $[u,v]$ lies entirely
on one side of the root. If the interval contains the root, the bit is
true when $v$ is the root by leftmost tie-breaking. If the root is
earlier, its value is at most the value at $v$, so the bit is false.
Consequently, when $\operatorname{CT}(w[i:i+h])=\operatorname{CT}(w[j:j+h])$,

$$
F(w,i+d,n)=F(w,j+d,n) \qquad \text{for all }d,n\in\mathbb N\text{ with }d+n\le h.
$$

### Five-letter phase recovery and six-letter source recovery

For $0\le p<6$ and any $a,b\in\Sigma$, define
$F_n(p,a,b)=F(f(a)f(b),p,n)$. These windows fit in two codewords for
$n=5,6$. Both checks use all nine ordered pairs $(a,b)$ at each phase,
including $a=b$. In the table, the five-letter column gives all possible
values of $F_5$ at phase $p$. The six-letter columns give $F_6$ indexed
by the observed source letter, which is $a$ for $p<5$ and $b$ for $p=5$.

| Phase $p$ | Five-letter fingerprints | Six-letter fingerprint for $0$ | For $1$ | For $2$ |
| ---: | :--- | :--- | :--- | :--- |
| 0 | `0000000000`, `0000000001`, `0000000111` | `000000000100000` | `000000000000011` | `000000011100000` |
| 1 | `0000000011`, `0000010000`, `0001110000` | `000001000000001` | `000000001100111` | `000111000011111` |
| 2 | `0000110111`, `0010000001`, `0110001111` | `001000000100000` | `000011011100000` | `011000111100000` |
| 3 | `0111110000`, `1000010000`, `1001110000` | `100001000000000` | `011111000000000` | `100111000000000` |
| 4 | `0010000000`, `0110000000`, `1110000000` | `001000000000000` | `111000000000000` | `011000000000000` |
| 5 | `1000000000` | `100000000000001` | `100000000000000` | `100000000000111` |

The five-letter sets for different phases are disjoint, so
$F_5(p,a,b)=F_5(q,c,d)$ implies $p=q$. At a common phase $p$,
$F_6(p,a,b)=F_6(p,c,d)$ implies $a=c$ for $p<5$ and $b=d$ for
$p=5$. These are `phase_of_signature` and `letter_of_signature` in Lean.

### Half-lengths three and four

For $h\in\{3,4\}$, the two adjacent halves starting at phase $p$ fit
in $U=f(a)f(b)f(c)$ because $p+2h\le13\le18$. Here $a,b,c$ are the
three source letters starting at index $\lfloor i/6\rfloor$.
Square-freeness at half-length one supplies $a\ne b$. The check
`short_exclusion` compares $F(U,p,h)$ and $F(U,p+h,h)$ for all six phases
and all $3\cdot2\cdot3=18$ triples with $a\ne b$ and $c$ arbitrary.

| $h$ | $p$ | First-half fingerprints | Second-half fingerprints |
| ---: | ---: | :--- | :--- |
| 3 | 0 | `000` | `011`, `100` |
| 3 | 1 | `000` | `001`, `011`, `111` |
| 3 | 2 | `000`, `001`, `011` | `100` |
| 3 | 3 | `011`, `100` | `000` |
| 3 | 4 | `001`, `011`, `111` | `000` |
| 3 | 5 | `100` | `000`, `001`, `011` |
| 4 | 0 | `000000` | `001000`, `011000`, `111000` |
| 4 | 1 | `000000`, `000001`, `000111` | `100000` |
| 4 | 2 | `000011`, `001000`, `011000` | `000000` |
| 4 | 3 | `011111`, `100001`, `100111` | `000000`, `000001`, `000111` |
| 4 | 4 | `001000`, `011000`, `111000` | `000011`, `001000`, `011000` |
| 4 | 5 | `100000` | `011111`, `100001`, `100111` |

The sets in each row are disjoint except at $h=4,p=4$. There the shared
fingerprint `001000` in the first and second halves requires $a=b=0$,
and `011000` requires $a=b=2$. Both contradict $a\ne b$. This yields
zero agreements in 108 comparisons at each half-length, so the half-trees
differ.

### Unbounded half-lengths

Suppose the halves at $i$ and $i+h$ have equal trees for $h\ge5$.
The fingerprints of their first five letters agree, forcing
$i\bmod 6=(i+h)\bmod 6$. Write $h=6k$ with $k>0$ and $i=6n+p$.

For each $0\le j<k$, the six-symbol windows at offset $6j$ lie in their
respective halves. Their fingerprints give
$F_6(p,s_{n+j},s_{n+j+1})=F_6(p,s_{n+k+j},s_{n+k+j+1})$. With
$\delta=0$ for $p<5$ and $\delta=1$ for $p=5$, this yields
$s_{n+\delta+j}=s_{n+\delta+k+j}$ at every $j<k$. Those equalities give
a square of half-length $k$ at source index $n+\delta$.

### An infinite source

Let $m_i$ be the parity of the binary digit sum of $i$, so
$m_{2j}=m_j$ and $m_{2j+1}=1-m_j$. The bit word has no overlap
$m_{i+j}=m_{i+r+j}$ for $0\le j\le r$ with $r>0$. For odd $r$, each
adjacent pair in the first $r+1$ bits has a copy at the opposite parity.
A pair starting at an even index consists of distinct bits by the
recurrence. All the first $r+1$ bits therefore alternate, making the
endpoints different and contradicting $m_i=m_{i+r}$. For even $r$,
retaining the indices of the parity of $i$ and using the recurrence gives
an overlap of period $r/2$ at $\lfloor i/2\rfloor$. Descent excludes all
positive periods.

Set $s_i=1+m_{i+1}-m_i$, using integer differences so that $s_i\in\Sigma$.
A source square of half-length $k>0$ at $n$ would make
$m_{n+k+j}-m_{n+j}$ constant for $0\le j\le k$, by equality of
successive differences. Calling the constant $C$, its two endpoint
instances give $m_{n+2k}-m_n=2C$. The bit values force $C=0$, giving the
excluded overlap. Thus $s$ is square-free and $f(s)$ witnesses the theorem.

## Falsifier

A shared five-letter fingerprint at two different phases or a shared
six-letter fingerprint for two different observed letters at the same
phase would defeat the corresponding recovery step. A matching
fingerprint pair for an allowed short context would defeat the short-case
argument. A square-free source whose encoded word has equal half-trees
at any $i\ge0$ and $h\ge3$ would falsify the universal code claim.

## Evidence

The Lean module states the results as `code_injective`,
`universal_width_six` and `shibata_ternary_witness`. The three finite
fingerprint lemmas above use ordinary `decide`.
[Lean source](../D5/S1/Words/Cartesian/TernarySquareFreeCode.lean) · [Blueprint](../Blueprint/D5/S1/Words/Cartesian/TernarySquareFreeCode.md)

The public standalone replay supplies an independent width-six witness
using `100010`, `100022` and `102221` in source-letter order. It
computes the ordered trees by splitting at the first zero, then the first
one in zero-free pieces, with a right chain for constant pieces.
[Public finite replay](https://github.com/the-omega-institute/trureturing/issues/36941#issuecomment-7296739866)

## Triage

`theorem`. The construction gives an affirmative answer to
$(\sigma,\ell)=(3,3)$ and proves the stronger preregistered uniform-code
event at $q=6$.

### What the settlement shows

The same witness works at any higher threshold and under order-preserving
inclusion in a larger alphabet. The construction establishes width-six
sufficiency. The minimum admissible width and the classification of
other codes remain open here.

## ASSUMED-UNVERIFIED

Publication priority is unverified.
