---
bibkey: moreira2026growth
authors: Joel Moreira and Leo Versteegen
year: 2026
title: "Growth rates for infinite sumsets in sets with positive density"
doi: 10.48550/arXiv.2612.30790
url: https://arxiv.org/abs/2612.30790v1
claim: "Question 9.3 asks for a set of lower Banach density 1−epsilon whose contained full sumsets with a k-element first summand all have arbitrarily small shift ratios at arbitrarily late positive indices, as in (2). Question 9.4 asks for the obstruction at lower Banach density one with an infinite first summand, for full and restricted sumsets. Question 9.5 asks for a partition into two colors such that every monochromatic full sumset with a two-element first summand obeys (2)."
strata_touched:
  - D5/S3/Arith/Additive/MoreiraVersteegen/FiniteStage
  - D5/S3/Arith/Additive/MoreiraVersteegen/InfiniteAssembly
  - D5/S3/Arith/Additive/MoreiraVersteegen/Question94
  - D5/S3/Arith/Additive/MoreiraVersteegen/TwoColor
license: CC-BY-4.0
triage: anchor
---

# Growth rates for infinite sumsets

## Verified locator

Joel Moreira and Leo Versteegen, *Growth rates for infinite sumsets in
sets with positive density*, arXiv:2612.30790v1, submitted 18 December 2026.

- Versioned abstract and CC BY 4.0 license record — https://arxiv.org/abs/2612.30790v1
- arXiv DOI — 10.48550/arXiv.2612.30790
- Versioned PDF — https://arxiv.org/pdf/2612.30790v1
- SHA-256 of the v1 PDF, matched to the local source copy — 013057aeb3d8020818f1f9cc5f7d0b85e7407aedf878ccf72f18bba826773a44
- Page 2, Theorem 1.3 and equation (2) — https://arxiv.org/html/2612.30790v1#S1.E2
- Page 16, Question 9.3 and its preceding paragraph — https://arxiv.org/html/2612.30790v1#S9.Thmtheorem3
- Page 17, Question 9.4 and its restricted variant — https://arxiv.org/html/2612.30790v1#S9.Thmtheorem4
- Page 17 gives Question 9.5 and the preceding three-coloring consequence of Theorem 1.3. [arXiv:2612.30790v1](https://arxiv.org/pdf/2612.30790v1#page=17)
- Page 5, proof of Theorem 1.3, for the natural-number convention.

## Source semantics

The paper defines the unrestricted sumset by \(B+C=\{b+c:b\in B,c\in C\}\)
and explicitly writes \([N]:=\{1,\ldots,N\}\) on p. 2. Its lower Banach
density is

$$
d_*(A)=\lim_{N\to\infty}\inf_{M\in\mathbb N}
\frac{|A\cap\{M+1,\ldots,M+N\}|}{N}.
$$

Equation (2) reads

$$
\liminf_{N\to\infty}\frac{|C\cap[N]|}{H(N)}=0.
$$

For this nonnegative real quotient, (2) means that for each real
\(\delta>0\) and each positive integer \(K\), there is a positive integer
\(N\ge K\) with \(|C\cap[N]|/H(N)<\delta\).

Question 9.3 asks whether for every divergent \(H:\mathbb N\to\mathbb N\)
and every \(\varepsilon>0\) there exist \(k\in\mathbb N\) and \(A\) with
\(d_*(A)=1-\varepsilon\) such that every \(B,C\subseteq\mathbb N\) with
\(B+C\subseteq A\) and \(|B|=k\) satisfies (2). The preceding paragraph
asks to raise the density above \(1/2\), corresponding to
\(0<\varepsilon<1/2\). The full feasible range is \(0<\varepsilon\le1\).
For \(\varepsilon>1\) the density requested in the printed question is negative.

The proof of Theorem 1.3 distinguishes \(\mathbb N_0\) from \(\mathbb N\)
and refers to the two summand indices as positive integers. The proof of
Theorem 1.6 likewise distinguishes finite subsets of \(\mathbb N_0\) from
subsets of \(L\subseteq\mathbb N\). These uses support reading \(\mathbb N\)
as the positive naturals. The explicit definition of \([N]\) fixes the shift
count independently of the convention for the ambient set.

Question 9.4 fixes the lower Banach density at one and replaces the size
condition on the first summand by infinitude. Its second variant restricts
the sums to \(b+c\) with \(b\in B\), \(c\in C\), and \(b<c\).
Both variants use Equation (2) for every eligible pair in the same \(A\)
for each given divergent \(H\).

Question 9.5 asks for two color classes such that each monochromatic
full sumset \(B+C\) with \(|B|=2\) satisfies (2). The preceding paragraph
deduces a three-coloring from the set constructed by Theorem 1.3 for a
prescribed divergent \(H\). With that quantifier order, the two-coloring
may depend on \(H\). [Question 9.5, p. 17](https://arxiv.org/pdf/2612.30790v1#page=17)

## Formal result and provenance

The single public assembly result is
`D5/S3/Arith/Additive/MoreiraVersteegen/InfiniteAssembly.question_9_3`.
For each \(\varepsilon>0\), a single positive \(k\) works for every
divergent positive-natural function \(H\) exactly when \(\varepsilon\le1\).
All three sets \(A,B,C\) are restricted to the positive naturals. The
infima of the densities over positive offsets converge to
\(1-\varepsilon\) as the positive window length tends to infinity.
Their limit gives the source lower Banach density. The sumset condition
holds simultaneously for every compatible pair \(B,C\) with \(|B|=k\),
and the shift count uses the closed interval \([1,N]\).
The theorem expresses (2) with `MoreiraVersteegen.sourceGrowthZero`.

The argument uses the [finite symmetric Lovász local lemma](../../D5/S3/Combinatorics/Probability/FiniteLovaszLocalLemma.lean).
The upstream source and license are recorded in the [associated Library note](../GraphInvariants/atlas2026finitelovasz.md).
The uniform floor quotas, translate incidence calculation, recurrent
patterns and aligned exhaustion yield the obstruction. The construction
gives uniform interval densities before restricting the witness to positive
naturals. The v1 source
presents the question as open. Publication priority outside the checked
literature and repository material remains unverified.

`D5/S3/Arith/Additive/MoreiraVersteegen/TwoColor.question_9_5` supplies
one coloring \(\chi:\mathbb N_0\to\operatorname{Fin}2\) for each divergent
positive-natural \(H\). Each color occurs at a positive integer.
The formal statement strengthens the source question by allowing arbitrary
\(B,C\subseteq\mathbb N_0\) with two distinct members \(a<b\) in \(B\).
For every color \(i\), if \(B+C\subseteq\chi^{-1}(\{i\})\), then (2)
holds, expressed by `MoreiraVersteegen.sourceGrowthZero` from the Q9.3
assembly. The count still uses the closed positive prefix \([1,N]\).
The published question is the special case of positive sets with
\(|B|=2\), using the two nonempty positive color classes.
`TwoColor.question_9_5_fixed_coloring_fails` proves that every coloring
fixed in advance admits a divergent positive-natural \(H\), a color \(i\),
and positive sets \(B,C\) with \(|B|=2\), \(B=\{1,2\}\) or \(B=\{1,3\}\),
and infinite \(C\). The full sumset \(B+C\) is contained in the color-i
fiber, (2) fails, and the closed-prefix quotient tends to one.
[Lean source](../../D5/S3/Arith/Additive/MoreiraVersteegen/TwoColor.lean) ·
[Issue #46382](https://github.com/the-omega-institute/trureturing/issues/46382)
