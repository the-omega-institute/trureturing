---
slug: yaqubi-mirzavaziri-designated-triplet-statistic
bibkey: yaqubi2026designatedsummands
doi: 10.48550/arXiv.2611.05623
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Partitions/DesignatedSummands.marked_count_coeff
---

# A three-cycle statistic for tuples of designated partitions

## Problem

Daniel Yaqubi and Madjid Mirzavaziri, *Partitions with designated summands: k-tuples and their congruences*, Problem 6.5, ask the following. [arXiv:2611.05623v2, §6, p. 20](https://arxiv.org/pdf/2611.05623v2#page=20)

> For k ≡ 1 (mod 3) with k ≥ 4, find a natural statistic on k-tuples of designated partitions of size 3n + 2 whose values modulo 3 divide them into three classes of equal size, preferably through an explicit bijection on Young diagrams.

The tuples are ordered, with $k=3j+1$, $j\ge 1$, and total size $N=3n+2$, $n\ge 0$. Empty components are allowed. In each component, exactly one occurrence is designated for each positive row length present.

## Motivation

`DesignatedSummands.marked_count_coeff` identifies the cardinality of the actual marked tuples with the source's coefficient count $A_k(N)$. Problem 6.5 asks for a statistic computed from the diagrams that exhibits this count as three equal classes. [Issue #41577](https://github.com/the-omega-institute/trureturing/issues/41577)

## Gap

Theorem 3.3 already gives $3\mid A_k(3n+2)$ for the stated $k$. Proposition 5.4 rotates the first $j$ triples while fixing the last component. Corollary 5.5 handles the remaining fixed tuples by reducing their count to the single-component pd-rank result. Problem 6.5 asks for one statistic on all the tuples. Hao's single-component decomposition supplies three extra diagrams that can rotate along with the first $j$ triples. [Theorem 3.3](https://arxiv.org/pdf/2611.05623v2#page=5) · [Proposition 5.4 and Corollary 5.5](https://arxiv.org/pdf/2611.05623v2#page=18) · [Hao, Lemma 3.1](https://arxiv.org/pdf/2103.02135v1#page=7)

## Route

Apply Robert X. J. Hao's Lemma 3.1 to the last component, of size $m$. At a row length $\ell$ of multiplicity $m_\ell$ and one-based mark index $i_\ell$, send all copies to an ordinary partition $\alpha$ if $i_\ell=1$. Otherwise send $i_\ell$ copies to $\beta$ and the remaining copies to $\alpha$. For $\beta$-multiplicity $b_\ell$, put $\lfloor b_\ell/2\rfloor$ rows of length $\ell$ in $Q_2$ if $b_\ell$ is even. If $b_\ell$ is odd, put $(b_\ell-3)/2$ such rows in $Q_2$ and one part $3\ell$ in $D$. Thus $Q_2$ is the half-scaled third even-part diagram of Hao's quintuple and $D$ has distinct positive multiples of three. In reverse, $b_\ell=2\,\mathrm{mult}_{Q_2}(\ell)+3\,\mathbf 1_{3\ell\in D}$. Add back the multiplicity from $\alpha$ and mark the first copy if $b_\ell=0$, or copy $b_\ell$ otherwise, whenever the resulting multiplicity is positive. [Hao, Lemma 3.1, pp. 7–8](https://arxiv.org/pdf/2103.02135v1#page=7)

Hao's other two even-part diagrams come from the 2-quotient of $\alpha$. The construction pads $\alpha$ to $L=4m+2$ rows and uses the finite beta set $\{\alpha_i+L-i:1\le i\le L\}$. Decode the even positions $2u$ as runner coordinates $u$ for $Q_0$ and the odd positions $2u+1$ for $Q_1$, in that order. Each runner decodes by sorting its coordinates in descending order and subtracting the staircase offsets for its length. With $a$ beads on the even runner and $d=a-(2m+1)$, packing both runners gives core weight $d(2d-1)$. Indeed the packed positions sum to $a(a-1)+(L-a)^2$, and subtracting $\binom L2$ gives that formula. The two runner capacities $a$ and $L-a$ are at least $m$, so all the rotated quotients fit. The fixed weight and the last-component size are
$$
C=d(2d-1)+\sum_{p\in D}p,\qquad
m=C+2\bigl(|Q_0|+|Q_1|+|Q_2|\bigr).
$$

Arrange the first $3j$ marked diagrams in consecutive triples and append $(Q_0,Q_1,Q_2)$ as the last row. For the zero-based column $c$, let $V_c$ be the sum of its marked-diagram sizes plus $2|Q_c|$. Set $S=V_1+2V_2$ and $W=V_0+V_1+V_2=N-C$. Because $d(2d-1)$ is $0$ or $1$ modulo three and the sum over $D$ is divisible by three, $w=W\bmod 3$ is $1$ or $2$. Right-rotate every triple by $w$ positions, keeping $m$, $a$ and $D$ fixed. Recover $\alpha$ by encoding the rotated $Q_0,Q_1$ at the two fixed capacities and merging the even and odd positions. Then restore the marks by the inverse above. The rotation preserves the total weight of the last row and of the entire tuple. A single right step changes $S$ by $W$ modulo three, so the resulting permutation $T$ satisfies $S(Tx)\equiv S(x)+w^2\equiv S(x)+1\pmod 3$. The step size is constant along the orbit and $T^3x=x$.

## Falsifier

A marked tuple of the stated size for which reconstruction loses a mark, changes total size, fails $T^3x=x$, or fails the unit residue shift would falsify the construction. When $w=2$, a single right step advances the statistic by two, and two right steps give the required unit shift.

## Evidence

The frozen Lean theorem [`YaqubiMirzavaziriThreeCycle.result`](../D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/YaqubiMirzavaziriThreeCycle.lean#L715) uses the original ordered `DesignatedSummands.MarkedTuple` type. For all natural $j,n$, it proves on `MarkedTuple (3 * j + 1) (3 * n + 2)` that

- three applications of the explicit permutation `rotate` return every tuple to itself,
- the natural-valued `statistic` increases by one in $\mathbb Z/3$ under `rotate`, and
- the two subtype cardinalities `Fintype.card` are equal for every pair of residues $a,b\in\mathbb Z/3$.

The case $j\ge1$ covers Problem 6.5, and $j=0$ gives the single-component case. The matching Blueprint Scribe attaches a `Proved` resolution claim to `result`. The freeze record lists `Classical.choice`, `Quot.sound`, and `propext` for this theorem. [Freeze record](../Golden/Frozen/state/D5/S3/Combinatorics/Partitions/DesignatedSummandRotation/YaqubiMirzavaziriThreeCycle.lean.json)

For example, the cardinality of each residue fiber is $A_k(N)/3$, giving the following values.

| $k$ | $N=2$ | $N=5$ | $N=8$ |
|---:|---:|---:|---:|
| 4 | 6 | 180 | 3,021 |
| 7 | 14 | 1,022 | 35,693 |

## Triage

- **Proved by the action.** Every orbit has exactly three elements and meets the residue-zero fiber once. The orbit count is $A_{3j+1}(3n+2)/3$. Equidistribution also holds separately at each fixed choice of $m$, runner index $a$ and $D$, and after fixing the total size of each of the first $j$ triples, because $T$ preserves all these data.
- **Proved scope of the rotation.** At arbitrary total size the same argument works on every residual fiber with $W\not\equiv0\pmod3$. When $W\equiv0$, every simultaneous cyclic shift preserves the residue of $S$. For $N\equiv0,1\pmod3$ a fiber with $W=0$ is realized by empty movable diagrams, a core of size $N\bmod3$, and a single residual part of size $N-(N\bmod3)$ when positive. Thus $N\equiv2\pmod3$ is exactly the progression on which this rotation supplies a unit shift in every residual fiber.
- **Proved source consequence.** The action realizes the modulo-three case of Theorem 3.3 for $k\equiv1\pmod3$. The source gives the higher-power divisibility separately and poses a further question about a crank for $k$-tuples. [Theorem 3.3](https://arxiv.org/pdf/2611.05623v2#page=5) · [§6](https://arxiv.org/pdf/2611.05623v2#page=20)

## ASSUMED-UNVERIFIED

Publication priority for the full tuple statistic remains unverified. [Issue #41577](https://github.com/the-omega-institute/trureturing/issues/41577)
