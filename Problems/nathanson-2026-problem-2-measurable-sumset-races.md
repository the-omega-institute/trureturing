---
slug: nathanson-2026-problem-2-measurable-sumset-races
bibkey: nathanson2026sumsetraces
doi: 10.48550/arXiv.2601.11490
url: https://arxiv.org/abs/2601.11490v1
triage: theorem
motivation_gids:
  - D5/S3/Arith/Additive/NathansonProblem15.nathanson_problem15
---

# Nathanson Problem 2 on real measurable sumset races

## Problem

For every pair of integers $n,H\ge2$ and every real array $\theta_{i,h}$, with $1\le i<n$ and $1\le h\le H$, Melvyn B. Nathanson asks for Lebesgue-measurable sets $A_1,\ldots,A_n\subseteq\mathbb R$ satisfying
$$
\mu(hA_i)-\mu(hA_{i+1})=\theta_{i,h}.
$$
Here $\mu$ is Lebesgue measure and $hA$ is the $h$-fold Minkowski sum with repetitions allowed. The displayed difference has the sign used in the question. The construction below gives compact sets with exactly $H+4$ nondegenerate closed interval components, a common convex hull, and identical sumsets as sets at every integer order $h\ge H+1$. [Problem 2, printed p. 3](https://arxiv.org/pdf/2601.11490v1#page=3) · [Bibliographic note](../Library/Convexity/nathanson2026sumsetraces.md)

## Motivation

The frozen theorem for Nathanson's separate Problem 15 prescribes interval occurrences in iterated finite integer sumsets. Here the data are real differences of lengths. The source's Theorem 5 proves the real-line prescription when the array is a single positive real multiple of an integer array. Its proof first isolates the contribution of a variable set under Minkowski addition by an interval. [Frozen integer-sumset prescription](../D5/S3/Arith/Additive/NathansonProblem15.lean) · [Nathanson, Theorem 5, p. 3 and §3, pp. 4–11](https://arxiv.org/pdf/2601.11490v1#page=3)

## Gap

Nathanson's Lemma 1 gives the twofold filling and subsequent interval powers. Lemma 2 isolates the contribution from exactly one copy of the translated component. Lemmas 3–5 give the gap-multiplicity calculation and integer-array prescription. Nathanson credits the discrete construction of Fox, Kravitz and Zhang. Their journal Theorem 2 prescribes differences of cardinalities over two finite integer sets, and Corollary 5 gives the many-set statement for any infinite abelian group. These are Theorem 1.2 and Corollary 1.5 in arXiv v1. The real-line proof uses the same isolation and replaces variable integer gap multiplicities with one continuously variable gap per order. [Nathanson, §3](https://arxiv.org/pdf/2601.11490v1#page=4) · [Fox, Kravitz and Zhang, Electronic Journal of Combinatorics 33(1), P1.56, Theorem 2, Corollary 5 and §2.1](https://doi.org/10.37236/14406) · [Fox–Kravitz–Zhang, arXiv v1](https://arxiv.org/html/2506.05691v1)

## Route

### Prescribing the lengths of the gaps

Fix $n,H$ and a real array as above. Set $v_{1,h}=0$ and $v_{i+1,h}=v_{i,h}-\theta_{i,h}$ for $1\le h\le H$. Append $v_{i,H+1}=0$ for each $i$. Define $q_{i,r}=v_{i,r}-v_{i,r+1}$ for $1\le r\le H$, so that $\sum_{r=h}^H q_{i,r}=v_{i,h}$. Choose
$$
\delta=\frac{1}{16H^2},\qquad M=\max_{i,r}|q_{i,r}|,\qquad L=1+\frac{4M}{\delta}.
$$
For each $i,r$, define $g_{i,r}=(r-\tfrac12)\delta-q_{i,r}/L$. Since $M/L<\delta/4$, including when $M=0$, these lengths satisfy
$$
(r-1)\delta < (r-\tfrac34)\delta < g_{i,r}
< (r-\tfrac14)\delta < r\delta.
\tag{1}
$$
Let $J=[7/6,5/3]$ and $a_r=7/6+2Hr\delta$. Remove the open intervals $(a_r,a_r+g_{i,r})$ from $J$ to obtain $Y_i$. The first gap starts to the right of $7/6$, successive starts are $2H\delta$ apart, and all lengths are less than $H\delta$. The last right endpoint is below $7/6+(2H^2+H)\delta=7/6+1/8+1/(16H)<5/3$. Thus the gaps have strictly separated closures in the interior of $J$. The $H+1$ surviving closed interval components have positive lengths and include both endpoints of $J$.

For any $t\ge0$, one has the set identity
$$
Y_i+[0,t]=[7/6,5/3+t]\setminus
    \bigcup_{r=1}^H (a_r+t,a_r+g_{i,r}),
\tag{2}
$$
where an open interval with left endpoint at least its right endpoint is empty. Every sum belongs to the displayed hull. A point in an interval on the right-hand exclusion list cannot be $y+s$ with $0\le s\le t$ and $y\in Y_i$, because then $a_r<y<a_r+g_{i,r}$. Conversely, within $J$, every point already in $Y_i$ can use $s=0$. Any other point of $J$ outside the exclusion list lies in an original gap and within distance $t$ to the right of its retained left endpoint. The part of the enlarged hull to the right of $5/3$ uses the retained right endpoint $5/3$. Thus the excluded gaps, which remain disjoint, have lengths $(g_{i,r}-t)_+$.

Put $t_h=(h-1)\delta$. For $1\le h\le H$, (1) gives $g_{i,r}>t_h$ exactly when $r\ge h$, including the cases $h=1$ and $h=H$. Taking lengths in (2) and telescoping,
$$
\begin{aligned}
\mu(Y_i+[0,t_h])
 &=\tfrac12+t_h-\sum_{r=h}^H (g_{i,r}-t_h)\\
 &=\tfrac12+t_h-\sum_{r=h}^H\big((r-\tfrac12)\delta-t_h\big)+v_{i,h}/L .
\end{aligned}
\tag{3}
$$
The hull length and the sum in the last line are common across $i$. The difference for successive $i$ is $\theta_{i,h}/L$. This uses one adjustable length per sampling order. The linear change in the length at sample $h$ is the negative sum of the length changes for $r\ge h$, and first differences invert these tail sums.

### Passing from interval expansions to iterated sumsets

Let $X=[0,5/6]\cup[2,17/6]$, $Z_i=X\cup Y_i$, and $B_i=[0,\delta]\cup(4+Z_i)$. For $k\ge2$ we have
$$
kZ_i=[0,17k/6].
\tag{4}
$$
At $k=2$, $2X$ contains $[0,5/3]$, $[2,11/3]$ and $[4,17/3]$. Since $7/6\in Y_i$, $2Z_i$ also contains $7/6+X=[7/6,2]\cup[19/6,4]$. Their union fills $[0,17/3]$, and $Z_i\subset[0,17/6]$ gives the reverse inclusion. For $k\ge3$, classify summands from $X$ by the number $j$ in its second component. This yields $kX=\bigcup_{j=0}^k[2j,2j+5k/6]$. Adjacent intervals overlap since $5k/6\ge2$, so $kX$ already fills $[0,17k/6]$. The inclusion $X\subseteq Z_i\subseteq[0,17/6]$ then gives (4) for $k\ge3$.

For any $h\ge1$, classifying the $h$ summands from $B_i$ by the number $k$ in its translated part gives
$$
hB_i=[0,h\delta]\ \cup\ (4+Z_i+[0,t_h])\
       \cup\ \bigcup_{k=2}^h[4k,\,4k+17k/6+(h-k)\delta].
\tag{5}
$$
Here the sum of zero copies is $\{0\}$ and the final union is empty at $h=1$. Formula (4) makes that entire union independent of $i$.

For $1\le h\le H$, $h\delta\le1/(16H)\le1/32$ and $0\le t_h<1/6$. In (5) the first block ends below $4$, the middle one ends below $7$, and the last union starts at $8$ when present. That union is treated as a single set for additivity of measure, since the intervals indexed by its individual $k$ can overlap. Within the middle block the three pieces before translation are
$$
[0,5/6+t_h],\qquad Y_i+[0,t_h],\qquad [2,17/6+t_h].
$$
They are mutually disjoint by $5/6+t_h<7/6$ and $5/3+t_h<2$. Translation invariance and (3) therefore give $\mu(hB_i)-\mu(hB_{i+1})=\theta_{i,h}/L$.

For $h\ge H+1$, $t_h\ge H\delta>g_{i,r}$ for every $i,r$, so (2) makes $Y_i+[0,t_h]=J+[0,t_h]$ for all $i$. All three expressions in (5) are now sets independent of $i$. This proves equality of the actual sumsets, including at $h=H+1$. The separation used for the measure calculation at the small orders can fail at large orders. For example, if $h\delta\ge4$, the first block contains $4$ and meets the middle one. Formula (5) is a union identity at every order.

Finally take $A_i=\{Lx:x\in B_i\}$. Since $L>0$, dilation commutes with $h$-fold addition and multiplies the Lebesgue measure of each $hB_i$ by $L$. The differences are exactly $\theta_{i,h}$, and equality of the higher sumsets persists. The $H+1$ components coming from $Y_i$, the two from $X$, and the single interval $[0,\delta]$ are all strictly separated before dilation. Hence each $A_i$ has exactly $H+4$ nondegenerate closed interval components, is compact, and has convex hull $[0,41L/6]$. Each $hA_i$ is compact as the continuous image of the finite product $A_i^h$ under addition, so every measure used is finite and defined.

### The group parenthetical

The source adds “or, in a locally compact additive abelian group, Haar-measurable sets” without specifying a quantifier over groups. The real-line clause fixes Lebesgue measure. If the alternative is read universally, for every fixed locally compact abelian group and fixed Haar measure, it is false already at $h=1$, $n=H=2$. On $\mathbb Z$ with Haar measure $c$ times counting measure, a finite real difference requires both measures to be finite and lies in $c\mathbb Z$. Choose $\theta_{1,1}=c/2$. Even if the normalization were chosen after seeing the array, the two differences $1$ and $\sqrt{2}$ could never both lie in $c\mathbb Z$. On a compact group, $|\mu(A_1)-\mu(A_2)|\le\mu(G)<\infty$, so choose $\theta_{1,1}>\mu(G)$. Both obstructions occur in non-torsion groups, using $\mathbb Z$ and the circle respectively. The non-torsion hypothesis actually stated in Theorem 3 concerns relative order and is insufficient for universal arbitrary-real differences. If the ambient group may be chosen, $\mathbb R$ itself supplies the existence assertion. [Source, Theorem 3 and Problem 2, pp. 2–3](https://arxiv.org/pdf/2601.11490v1)

## Falsifier

For the construction to work, the translated gap endpoints in (2) must describe the actual Minkowski expansion, each surviving gap must belong to the correct tail sum, and the small-order blocks in (5) must be disjoint at the points where measure additivity is used. The all-order union identity supplies a separate test for set equality at $h=H+1$ and beyond. At those orders, the blocks may meet.

## Evidence

The question and registration give the source quantifiers and the higher-order equality tested by the proof. The candidate was already in the issue when the independent verification was registered. [Issue #37391](https://github.com/the-omega-institute/trureturing/issues/37391) · [Verification registration](https://github.com/the-omega-institute/trureturing/issues/37391#issuecomment-7306586217)

The standalone Lean implementer (Codex, GPT-6 family, session `01a230e8-ea5d-76a2-b057-e0afb195101b`) reports that `Nathanson.nathanson_problem_two_real` compiled in Lean 4.35.0 with Mathlib at `56a005855ea17e0b0958f73ec801ae140b0a1679`. The endpoint gives compact witnesses represented by at most $H+4$ closed intervals, measurability and finite Lebesgue measure of every iterated sumset, the full real prescription in the displayed sign convention, and equality of the actual sumsets for all integer $h\ge H+1$. The reported transitive axioms are `propext`, `Classical.choice`, `Quot.sound`. The written proof establishes the exact number of components, common convex hull and Haar-measure conclusions.

The reported command was `bash "$ARTIFACT_ROOT/NathansonMath/check.sh"`, exit 0. The script ran `lean -j 2 -DwarningAsError=true -R "$scope" -o "$scope/$module.olean" "$scope/$module.lean"` in the order Geometry, Gaps, Isolation, Parameters, Result and Axioms against the pinned dependency oleans. The endpoint is in `NathansonMath/Result.lean`. The SHA-256 digests of the exact local inputs are

- `Axioms.lean` `cc71a96aefa8d6421c8173d11ba7e450ed92746ad2c696dd7aac237e83117d31`
- `Gaps.lean` `90b4ad46edbe9e964fbca0c975bba01c29c28321660bf7867e6743be2c16eed2`
- `Geometry.lean` `fb7d22a6784d3964b2425665e8ca696d8f413af8127d351e70a778597f26ab63`
- `Isolation.lean` `64d0e3ff44143aaed672c77b75e7caf7e101642acea85f0497c60d8312101388`
- `Parameters.lean` `9014f48efccbfe32d8f1c9b74a027acaf4959c62d720c9f65e839d8491b213b9`
- `Result.lean` `e6932dc8a9d455b85749abd0bf5fbe2f1822294ab6c3f0090126a40703c6dcb1`
- `check.sh` `42b11c227d89ad9168751a8795ed55f0ecdd4c18aed73047848b20411d7d79ab`

The standalone source files and script are local and have no public download in this delivery. This is an implementing-seat report of a scoped official-Mathlib build. Repository admission, freeze and strict backend replay were outside its scope. [Public written proof](https://github.com/the-omega-institute/trureturing/issues/37391#issuecomment-7307470776)

The independent source-proof worker reports a separate Lean run of seven supporting statements about interval expansion, perturbation bounds, gap survival and closure, telescoping, twofold filling, and small-order separation. The command was `lake env lean -j 2 --stdin`, exit 0, at the same Mathlib pin. The exact local stdin has SHA-256 `266e13848b14222716d614ec513171d2d18b40f3b0253353e9afa55e333bab5c`. The scope of that run was the seven auxiliary statements.

Fradelizi, Madiman, Marsiglietti and Zvavitch prove one-dimensional volume-deficit monotonicity and study fractional superadditivity of compact Minkowski-sum volumes. Meyer's largest-gap formula gives the threshold at which a real compact set plus a closed interval becomes an interval. That threshold corresponds to closing the last gap in (2). The prescription in (3) uses the lengths of all surviving gaps across the $H$ samples. Meyer's finite-convexification paper studies convex summands in ambient dimension at least two. [Fradelizi et al., §§3.1 and 4](https://doi.org/10.4171/EMSS/26) · [Meyer, arXiv:2405.00221v1, §2.1](https://arxiv.org/pdf/2405.00221v1) · [Meyer, arXiv:2610.26744v1, §1](https://arxiv.org/pdf/2610.26744v1)

Pebody's *The Dilate Rollercoaster* cites Nathanson's measurable-set paper as reference [7]. Its theorems concern cardinalities of sums of integer dilates of finite integer sets. The Nathanson problem solved there is the analogue of Problem 1 for Theorem 4 of arXiv:1604.08940. Nathanson's later survey treats integer-cardinality races in §8, including Problem 9 and Theorems 8–9. Kravitz treats inequalities in integer three-legged sumset races in §1.4.3. [Pebody v1](https://arxiv.org/pdf/2611.00217v1) · [Nathanson survey v4](https://arxiv.org/pdf/2603.15556v4) · [Kravitz v1](https://arxiv.org/pdf/2606.27087v1)

## Triage

Theorem on the real line. The universal fixed-group reading of the Haar-measure parenthetical is false, even among non-torsion groups. The existential group reading follows from the real-line result.

## ASSUMED-UNVERIFIED

The cited literature and the bounded title, identifier and repository search yielded no exact earlier solution for arbitrary real Lebesgue-measure differences. Incomplete citation coverage and inaccessible results leave publication priority undetermined.
