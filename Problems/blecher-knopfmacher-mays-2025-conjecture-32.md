---
slug: blecher-knopfmacher-mays-2025-conjecture-32
bibkey: blecher2025casting
doi: 10.1007/s00010-024-01094-w
url: https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Geometry/CrownOrderPolytopeEnumeration
---

# Northwest illumination of square cells in integer compositions

## Problem

Conjecture 32 states:

> The proportion of cells that are lit by North West light in compositions of $n$ tends to $3/8$ as $n\to\infty$.

For $n\ge1$, let $G_n$ sum the lit squares over all ordered compositions of $n$ into positive parts. Each part gives a column of stacked unit squares. Section 3 declares a square shaded when at most one of its boundary points is lit. The denominator counts all composition–square pairs. There are $2^{n-1}$ compositions, each with $n$ squares, so $G_n/(n2^{n-1})$ is also the expected lit fraction under a uniformly sampled composition. The empty composition at weight zero gives no geometric proportion. [Conjecture 32, p. 172](https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18) · [Square-cell convention, p. 161](https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=7) · [Issue #41679](https://github.com/the-omega-institute/trureturing/issues/41679)

## Motivation

Northwest visibility gives a record statistic after the paper's skew transform. The related composition equivalence `fixedLengthCompositionEquiv` represents positive-weight compositions of a fixed positive length by subsets of the $n-1$ interior cuts with cardinality one less than that length. Counting cut subsets gives the mean composition length $(n+1)/2$ used in the node estimate. [Source note](../Library/RecurrenceAlgebraic/blecher2025casting.md)

## Gap

The bridge from the skew count to the paper's square count must handle every real point on the closed boundary, including a ray that grazes a single corner. The ray from $(x,y)$ visits $(x-t,y+t)$ for real $t>0$ and is blocked if it enters any occupied open unit square. At an integral abscissa within the bargraph span, the ray clears each preceding column $i<x$ exactly when $x+y\ge i+1+h_i$, where $h_i$ is the column height. Equality allows contact with the boundary.

On the open west edge a clear ray gives visibility of the lower endpoint, and on the open exposed top edge it gives visibility of the left endpoint. The predecessor cutoffs are integral. The square blocks the interior points of its east and south edges, and a square above blocks the interior of a covered top edge. If the arithmetic cell test fails, the only possible clear point is one of the two upper corners, with mutually exclusive conditions. `realCellLit_iff_cellLit` proves the exact correspondence. In the reverse direction, the arithmetic test supplies a visible west edge or exposed top edge whose endpoints witness the paper's two-point test.

## Route

Write $s_j=h_j+j$, $M_j=\max(\{s_i:i<j\}\cup\{0\})$ and $d_j=\max(0,s_j-M_j)$ for zero-based columns. The node count telescopes to the largest skew height. The cell count makes one correction per nonfirst column with $d_j\ge2$. Every square in column zero is lit.

Lowering the marked part by one pairs a nonfirst jump of at least two at weight $n$ with a marked nonfirst strict record at weight $n-1$. A second bijection splits marked lit nodes into top marks, which are strict records, and nontop marks, which lower to marked lit nodes at the preceding weight. The omitted first record contributes exactly one per positive-weight composition. Writing $C_n=\operatorname{totalCells}(n)$ and $N_n=\operatorname{totalNodes}(n)$ gives

$$
C_n+N_{n-1}=N_n+N_{n-2}+2^{n-2}\qquad(n\ge2).
$$

Here $N_0=0$. The mean nodal count exceeds the mean composition length by a quantity in $[0,2]$. The upper bound counts tails of the excess by shortening a sufficiently tall part at a fixed distance from the right. Applying these node bounds at the three positive weights in the identity gives

$$
\frac38-\frac1{8n}\le\frac{C_n}{n2^{n-1}}\le\frac38+\frac{27}{8n}\qquad(n\ge3).
$$

The pointwise visibility equivalence gives $G_n=C_n$ at every weight. The exact pair count transfers the bounds and the squeeze to the real-ray quotient.

## Falsifier

Any occupied square where the real two-point test disagrees with the arithmetic edge test would invalidate the counting transfer. In a second column of height $b$ following height $a$, the lit-square count is zero if $b<a$, one if $b=a$, and $b-a$ if $b>a$. At $b=a-1>0$, its top square can have the upper-right corner as its sole clear point. The parenthetical in Section 3 about the upper-left point describes the lost square beneath a record. The single-point rule also covers the upper-right grazing case. The figures and the coefficients at weights 1 through 12 give finite checks on the interpretation, with $G_1=1$ and $G_2=4$ giving fraction one in each of the first two weights. [Figures 1–2, p. 156](https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=2) · [Section 3 and Theorem 7, pp. 161–163](https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=7)

## Evidence

The settling declaration is `BlecherIllumination.totalRealCells_proportion_tendsto`, with GID `D5/S3/Combinatorics/Compositions/BlecherRealRay.totalRealCells_proportion_tendsto`.

~~~lean
Tendsto (fun n : ℕ => (totalRealCells n : ℝ) / (totalBargraphCells n : ℝ))
  atTop (𝓝 (3 / 8 : ℝ))
~~~

`nwRayVisible_iff_cornerLit` gives the lattice-corner bridge for $x\le c.\mathrm{length}$. `totalRealCells` counts the squares satisfying `RealCellLit` over all compositions of the original weight. This is the counting convention for $G_2(q)$ in the paper's Theorem 7, where $q$ tracks that weight. `totalRealCells_eq_totalCells` identifies this count with the arithmetic numerator at every natural weight. `totalBargraphCells` counts all composition–square pairs, and `totalBargraphCells_eq` evaluates that count as $n2^{n-1}$. The limit is unconditional along natural weights. Lean uses the real quotient at $n=0$ and the proportion interpretation applies for $n>0$. [Physical source](../D5/S3/Combinatorics/Compositions/BlecherRealRay.lean) · [Theorem 7 and (11), p. 163](https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=9)

## Triage

Theorem. The settling statement concerns the aggregate proportion of square cells lit by northwest rays. The companion bounds give the error for each weight $n\ge3$. The paper treats the nodal and lit-column proportions separately. [Conjecture 32, p. 172](https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=18)

### What the settlement shows

- **Proved.** The aggregate correction identity at weights $n\ge2$ comes from lowering marked parts and partitioning marked nodes into top and nontop marks. Restoring one first record per composition of weight $n-1$ supplies the term $2^{n-2}$. The pointwise visibility bridge makes the correction applicable to the real square count. GIDs `D5/S3/Combinatorics/Compositions/BlecherIlluminationCounts.totalCells_add_totalNodes_succ` and `D5/S3/Combinatorics/Compositions/BlecherRealRay.realCellLit_iff_cellLit`.
- **Proved.** For every $n\ge3$ the real lit-square proportion is within $27/(8n)$ of $3/8$, with the sharper lower error from the displayed bounds in Route. This follows by substituting the exact numerator and denominator identities into the arithmetic bounds. The physical limit is the corresponding consequence along natural weights. GIDs `D5/S3/Combinatorics/Compositions/BlecherIlluminationLimit.totalCells_normalized_bounds`, `D5/S3/Combinatorics/Compositions/BlecherRealRay.totalRealCells_eq_totalCells`, `D5/S3/Combinatorics/Compositions/BlecherRealRay.totalBargraphCells_eq`, and `D5/S3/Combinatorics/Compositions/BlecherRealRay.totalRealCells_proportion_tendsto`.
- **Open in this dossier.** The sharp finite-weight error and higher-order asymptotics for the lit-square proportion remain undetermined by these bounds.

Conjecture 32 is the paper's final mathematical statement. Its nodal and lit-column asymptotics in Proposition 28, Theorems 29–30, and Corollary 31 have independent proofs. The settlement supplies the corresponding limiting value for squares. [Proposition 28 through Conjecture 32, pp. 171–172](https://link.springer.com/content/pdf/10.1007/s00010-024-01094-w.pdf#page=17)

## ASSUMED-UNVERIFIED

Literature completeness and historical priority outside the title, author and statistic searches remain unverified. [Source note](../Library/RecurrenceAlgebraic/blecher2025casting.md)
