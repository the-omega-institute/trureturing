---
slug: hooshmand-2026-g2-forward
bibkey: hooshmand2026infinitesubfactors
doi: 10.48550/arXiv.2604.08724
url: https://arxiv.org/abs/2604.08724v1
triage: theorem
motivation_gids:
  - D5/S3/Arith/Additive/HooshmandG2Forward.result
---

# Hooshmand §1.4(g2) on infinite left difference length

## Problem

For a group $G$ and a nonempty subset $A$, let $D_0=A$ and
$D_{n+1}=D_n^{-1}D_n$. Assume $G$ is countably infinite,
$\bigcup_{n\ge1}D_n=G$, and $D_n\ne D_{n+1}$ for every $n\ge0$.
The last condition expresses infinite left difference length.
A right subfactor is a subset $B\subseteq G$ for which multiplication on
$A\times B$ is injective and for which every superset $C\subseteq G$ with
injective multiplication on $A\times C$ satisfies $C=B$.
Put $S=\{|B|:B\text{ is a right subfactor}\}$, with $|B|$ the
cardinality of the subtype of $G$ determined by $B$.
The forward direction asks for right index $\aleph_0$, so the two right
subindices must both have that value.
The settlement proves $S=\{\aleph_0\}$ and
$\sup S=\inf S=\aleph_0$, including attainment.
[Left difference length](https://arxiv.org/html/2604.08724v1#S1.p3.5),
[Right subindices](https://arxiv.org/html/2604.08724v1#S1.Ex12),
[right index](https://arxiv.org/html/2604.08724v1#S1.I2.i1.p1.1),
[§1.4(g), including (g2)](https://arxiv.org/html/2604.08724v1#S1.SS4.p2.1).


设 $G$ 为可数无限群，$A$ 为非空子集。令 $D_0=A$，
$D_{n+1}=D_n^{-1}D_n$。在母问题 (g) 的前提 $\bigcup_{n\ge1}D_n=G$
下，(g2) 的正向问的是：若左差长度无限，即每个 $n\ge0$ 都有
$D_n\ne D_{n+1}$，右指标是否为 $\aleph_0$？右子因子 $B$ 是使
$A\times B$ 上的乘法为单射的包含极大子集。本证明给出所有这类
$B$ 的基数恰好构成单点集 $\{\aleph_0\}$，因此右上、右下子指标
同为 $\aleph_0$，且存在达到该值的右子因子。
[左差长度](https://arxiv.org/html/2604.08724v1#S1.p3.5)、
[右子指标](https://arxiv.org/html/2604.08724v1#S1.Ex12)、
[右指标](https://arxiv.org/html/2604.08724v1#S1.I2.i1.p1.1)、
[第 1.4 节 (g) 的前提及 (g2) 原文](https://arxiv.org/html/2604.08724v1#S1.SS4.p2.1)。

## Motivation

The positive iterates can cover the group without any single iterate
covering it. The question relates this behavior to the size of every
maximal packing by right translates of $A$.

## Gap

The tier-one preregistration found the countable consequence of a
non-right-syndetic difference set in Proposition 2.18(c) and Corollary
2.21. Section 1.1 gives the iteration–power identity and Equation (1)
gives the collision and maximal-cover criteria. Remark 2.8(a) treats
abelian groups.
[Candidate #36343](https://github.com/the-omega-institute/trureturing/issues/36343),
[pre-registration](https://github.com/the-omega-institute/trureturing/issues/36343#issuecomment-7276004472),
[Eq. (1)](https://arxiv.org/html/2604.08724v1#S1.E1),
[Prop. 2.18(c)](https://arxiv.org/html/2604.08724v1#S2.Thmdefinition18),
[Cor. 2.21](https://arxiv.org/html/2604.08724v1#S2.Thmdefinition21).

## Route

Every positive $D_n$ is invariant under inversion and contains the identity.
Thus $D_n\subseteq D_{n+1}$ for $n\ge1$.
Equation (1) implies $D_1B=G$ for a maximal direct $B$, because a point
outside $D_1B$ could be inserted without a collision. If $B$ were finite,
the positive cover and the chain property would give one $m\ge1$ with
$B\subseteq D_m$. Then
$G=D_1B\subseteq D_mD_m=D_{m+1}$.
The next iterate is also $G$, contradicting the hypothesis.
Any chain of direct subsets has a direct union, because two points in the
union belong to a common member of the chain. Zorn's lemma gives at least
one maximal $B$. Each such $B$ is infinite and inherits countability from
$G$. This proves the attained singleton and its two extrema.

## Falsifier

A finite maximal right subfactor under the three stated hypotheses
would falsify the conclusion. A failure of attainment would also falsify
the singleton equality. The covering-product argument rules out the
first and the chain-union argument rules out the second.

## Evidence

The theorem `D5/S3/Arith/Additive/HooshmandG2Forward.result` proves the
singleton equality and both extrema for every type universe with the stated
instances and hypotheses. [Lean result](../D5/S3/Arith/Additive/HooshmandG2Forward.lean),
[Blueprint](../Blueprint/D5/S3/Arith/Additive/HooshmandG2Forward.md),
[frozen module](../Golden/Frozen/state/D5/S3/Arith/Additive/HooshmandG2Forward.lean.json),
[compiled probe evidence](https://github.com/the-omega-institute/trureturing/issues/36343#issuecomment-7276706922).

## Triage

### What the settlement shows

- **Proved.** If finitely many right translates $D_1b$ covered $G$, the
  translating elements and $D_1$ would lie in a common positive iterate
  $D_m$. Because $D_m^{-1}=D_m$, their ordered product is contained in
  $D_mD_m=D_{m+1}$. The cover would give $D_{m+1}=D_{m+2}=G$,
  contradicting nonstabilization. This rules out right syndeticity of
  $D_1$ in arbitrary groups under the stated hypotheses on $A$ and its
  iterates.
- **Proved.** In the countably infinite setting of (g2), Hooshmand's
  Proposition 2.18(c) gives right index stability and right index
  $\aleph_0$ from the absence of a finite right-translate cover of
  $D_1$. Corollary 2.21 gives a countably infinite maximal packing by right
  translates of $A$ and says that every maximal solution of the collision
  equation is countably infinite. The Lean proof obtains attainment by
  Zorn's lemma and uses countability to give the singleton spectrum and
  both subindices. This proves the full forward implication of (g2).
  [Prop. 2.18(c)](https://arxiv.org/html/2604.08724v1#S2.Thmdefinition18),
  [Cor. 2.21](https://arxiv.org/html/2604.08724v1#S2.Thmdefinition21).
- **Refuted by the same witness as (g1).** The rational parabola in the
  countably infinite additive rational plane satisfies the positive cover.
  It has least stabilization index $2$, and its maximal right subfactors
  are full vertical fibers of size $\aleph_0$. The converse of (g2)
  therefore fails even under the parent question's cover hypothesis.
  [§1.4(g1) dossier](hooshmand-2026-g1-refutation.md).
- **Scope.** The finite-cover obstruction applies to arbitrary groups
  with a nonempty subset and exhaustive, nonstabilizing positive
  iterates. For countably infinite groups it supplies the absence of a
  finite right-translate cover needed for the countable right subindex
  conclusion. Clause (g3) has a separate hypothesis on bounded words
  in $A$ and remains outside this settlement.

## ASSUMED-UNVERIFIED

The literature screen found no explicit earlier statement of the
implication from exhaustive, nonstabilizing iterates to
non-right-syndeticity in arbitrary groups.
The Mathesis catalog at the pinned screened revision contained no match.
The full text of the older precursor at DOI 10.1142/S0219498820501017
was unavailable for inspection. Whether it contains the exact §1.4
forward implication remains unverified.
[Mathesis catalog](https://github.com/mathesis-papers/catalog/tree/90aa8e10eee60f99a7c4f16935ad63a31c6d345c).
