---
bibkey: johnson2026additive
authors: Laura Johnson, Ananthakrishnan Ravi
year: 2026
title: "The additive triple spectrum in 𝔽₃ⁿ"
doi: null
url: https://arxiv.org/html/2611.37848v1#S7.Thmtheorem6
claim: "Problem 7.6 asks which ordered additive triple counts are attainable when B is a disjoint union of at most k affine subspaces, possibly of different dimensions."
strata_touched:
  - D5/S3/Combinatorics/AdditiveTripleSpectrum/SpectrumFormula
  - D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats
  - D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlatParameters
license: citation-only
triage: anchor
---

# The additive triple spectrum in $\mathbb F_3^n$

## Verified locator

The paper counts ordered triples $(a,b,b')\in A\times B\times B$ with
$a+b=b'$. Problem 7.6 asks for the attainable values with $|A|=s$, $|B|=t$,
and $B$ a disjoint union of at most $k$ affine flats. The statement allows
different flat dimensions and assumes integers $1\le s,t\le 3^n$ and
$k\ge1$. The paper takes the ambient dimension to be an integer $n\ge1$.
[arXiv:2611.37848v1, §1](https://arxiv.org/html/2611.37848v1#S1) ·
[Problem 7.6](https://arxiv.org/html/2611.37848v1#S7.Thmtheorem6)

## One flat and two flats

Proposition 7.2 gives the spectrum for a single linear subspace $L$ of size
$t=3^d$. Its values are $jt$ for integers $j$ from $\max(0,s-(3^n-t))$
through $\min(s,t)$. The formula extends to any translate of $L$ because
translating both entries from $B$ preserves their difference. For two flats,
the Lean theorem `twoFlat_dimensions_iff` characterizes the realizable
integer dimensions $u=\dim U$, $w=\dim W$, and $i=\dim(U\cap W)$ by
$0\le i\le\min(u,w)$ and $u+w-i<n$. The strict bound leaves a coordinate
outside $U+W$ for the offset between flats.
[Proposition 7.2](https://arxiv.org/html/2611.37848v1#S7.Thmtheorem2) ·
[Dimension realizability](../../D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlatParameters.lean#L60)

For exactly two flats, `twoAffineFlats_tripleCount_iff` gives the attainable
counts as bounded weighted sums over feasible triples with $t=p+q$, where
$p=3^u$, $q=3^w$, $c=3^i$, and $h=3^{u+w-i}$. The five row weights are
$(p+q,p,q,c,0)$ with capacities $(c,p-c,q-c,2h,3^n-(p+q-c+2h))$. Choose
integer numbers of distinct shifts from the rows within these capacities
and with total selection size $s$. The dossier gives the coordinate
construction, the shift classes, and the exact spectrum
$\{0,1,2,3,4,6,7,9,12\}$ at $(s,t,n,k)=(2,6,3,2)$.
[Exact two-flat spectrum](../../D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlatParameters.lean#L135) ·
[Problem dossier](../../Problems/johnson-ravi-2026-additive-triple-spectrum.md#two-flats)

## Scope of the criterion

A finite rank test recognizes partitions of template differences that can
occur jointly in one configuration in $\mathbb F_3^n$. Each block is one
available shift. Its weight is the sum of the ordered-pair multiplicities of
the template differences in that block. A coefficient test selects exactly
$s$ distinct shifts, including the available zero-weight shifts. The current
Lean theorem gives the if-and-only-if result for finite sets in its equivalent
bounded-sum form with $t>0$, including $n=0$. With the paper's size bounds,
the zero-dimensional extension has $s=t=1$ and only the count $1$. The
dossier gives the coefficient expression and the one-flat translation
argument in ordinary mathematical prose. This criterion
determines the exact value set for every input of Problem 7.6. The partition
lattice can grow rapidly as $k$ and the number of template differences grow.
A simple closed classification of all intervals and gaps remains unproved here.
[General Lean theorem](../../D5/S3/Combinatorics/AdditiveTripleSpectrum/SpectrumFormula.lean) ·
[Rank and coefficient criterion](../../Problems/johnson-ravi-2026-additive-triple-spectrum.md#route)
