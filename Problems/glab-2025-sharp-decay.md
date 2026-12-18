---
slug: glab-2025-sharp-decay
bibkey: glabpruswisniowski2025achievement
doi: null
url: https://arxiv.org/abs/2512.17285v1
triage: theorem
motivation_gids:
  - D5/S3/Topology/Measures/AchievementResidueConverseRefutation.result
---

# Exact nullity threshold in Głąb and Prus-Wiśniowski's Problem 13

## Problem

Szymon Głąb and Franciszek Prus-Wiśniowski ask, “Can the constant $3$ in the first implication be replaced by a smaller number?” In Theorem 12, that implication assumes a fast-convergent positive series of sum one with $3^k r_k\to0$. It concludes that its achievement self-sum is a Cantor set of Lebesgue measure zero. [Problem 13](https://arxiv.org/html/2512.17285v1#Thmproblem13) · [Theorem 12](https://arxiv.org/html/2512.17285v1#Thmtheorem12)

### Formal reading

For a real sequence $a$ indexed by $n\ge 0$, define $r(a,n)=\sum_{j\ge0}a_{n+1+j}$. Write $E(a)$ for the `HasSum` values of subseries indexed by arbitrary subsets of $\mathbb N$. The twofold indexed Minkowski sum $E(a)+E(a)$ adds two independently chosen elements of $E(a)$. For every real $c>0$, `nullity_threshold` proves

$$
3\le c\ \Longleftrightarrow\ \bigl[\forall a:\mathbb N\to\mathbb R,\quad
 (\forall n,\ 0<a_n)\ \Longrightarrow\ \operatorname{HasSum}(a,1)
 \ \Longrightarrow\ (\forall n,\ r(a,n)<a_n)
 \ \Longrightarrow\ c^n r(a,n)\to 0
 \ \Longrightarrow\ \lambda(E(a)+E(a))=0\bigr].
$$

Any base guaranteeing the joint Cantor and nullity conclusion must therefore be at least three. The positive implication here establishes nullity. [Lean source](../D5/S3/Topology/Measures/GlabSharpDecay.lean)

## Motivation

The first implication of Theorem 12 gives a sufficient tail-decay condition. Problem 13 tests the exact positive base in that condition.

The residue-converse refutation for Problem 9 uses a full digit alphabet to identify a genuine achievement set with an interval. The self-sum in Problem 13 can produce a full digit alphabet from two independent subsums. [Problem 9 formalization](../D5/S3/Topology/Measures/AchievementResidueConverseRefutation.lean)

## Gap

The upper range calls for a uniform finite-depth estimate on the actual self-sum. The lower range calls for a normalized fast-convergent series with the required tail limit and positive self-sum measure.

## Route

Each of the two subseries independently selects an index or omits it. Their combined count at that index lies in $\{0,1,2\}$. Every count sequence is realized by selecting in the first subseries when the count is at least one and in the second when it is two.

Fix $n$ and one length-$n+1$ count prefix $p$. Let $S_p$ be its weighted sum. Every extension of $p$ lies in $[S_p,S_p+2r(a,n)]$ because the tail terms are nonnegative and each count is at most two. These $3^{n+1}$ intervals cover the whole self-sum, giving

$$
\lambda(E(a)+E(a))\le 2\,3^{n+1}r(a,n).
$$

For $c\ge3$, the right side is at most $6c^n r(a,n)$. The assumed limit gives nullity.

For $0<c<3$, take $a_n=2/3^{n+1}$ for $n\ge 0$. The geometric sum is one and $r(a,n)=1/3^{n+1}<a_n$. Thus the product $c^n r(a,n)=(c/3)^n/3$ tends to zero. The count representation gives exactly the sums $2\sum_{n\ge0}d_n/3^{n+1}$ for ternary digits $d_n$. For $x\in[0,2]$, expand $x/2\in[0,1]$. The all-two digit sequence gives $x=2$. Conversely the ternary fractions belong to $[0,1]$. The indexed self-sum is therefore $[0,2]$, of Lebesgue measure two.

Source index $k=n+1$ uses the same tail, so $c^k r_k=c\cdot c^n r(a,n)$. The two limits to zero are equivalent for $c>0$. At base three the middle-thirds example has source product one at every index.

## Falsifier

The upper estimate requires a cover of every point of the actual self-sum by the stated number and lengths of intervals. The lower range requires normalization, strict tail dominance, decay at every smaller positive base and both inclusions of the interval equality.

## Evidence

`nullity_threshold` uses the finite-depth lemma `volume_selfSum_le_prefix` in the limit comparison. Its reverse implication uses `middleThird_witness`, which establishes positivity, total one, strict tail dominance, decay at every smaller positive base and the interval equality for the same sequence. Both arguments use `mem_minkowski_iff` for the actual indexed sum, and the interval proof uses `Real.ofDigits_SurjOn` for the closed ternary range. [Lean source](../D5/S3/Topology/Measures/GlabSharpDecay.lean)

## Triage

### What the settlement shows

The nullity threshold is exactly three. The smaller-base interval also disproves the proposed weakening of Theorem 12's joint Cantor and nullity conclusion. [Theorem 12](https://arxiv.org/html/2512.17285v1#Thmtheorem12)

## ASSUMED-UNVERIFIED

Publication priority for the exact threshold is unverified. [Literature note](../Library/Topology/glabpruswisniowski2025achievement.md)
