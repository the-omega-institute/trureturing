---
bibkey: kalaimoitravaliant2010twogaussians
authors: Adam Tauman Kalai; Ankur Moitra; Gregory Valiant
year: 2010
title: "Efficiently learning mixtures of two Gaussians"
doi: 10.1145/1806689.1806765
url: https://people.csail.mit.edu/moitra/docs/2g-full.pdf
claim: "Definition 1 and Theorem 4 give robust identification of two univariate Gaussian mixtures by their first six raw moments, excluding internal coalescence."
strata_touched:
  - D5/S3/Analytic/Probability/ManoleHoFiniteSum
license: citation-only
triage: anchor
---

# Finite moment identification for two Gaussian mixtures

## Verified locator

DOI: https://doi.org/10.1145/1806689.1806765

Author-hosted full version: https://people.csail.mit.edu/moitra/docs/2g-full.pdf

The STOC paper occupies pages 553–562. In the author-hosted full version,
Definition 1 and Theorem 4 occur on printed page 5, PDF page 6. The full PDF
has SHA-256 `3511107f15e89021c47a1ffbdee2523c5527d7f8a9a2cfec3ec107d2a4056034`.

## Exact scope

Write each mixture as a sum of two Gaussian probability densities with positive
weights summing to one. An epsilon-standard pair has all component variances
at most one, all weights at least epsilon, and all absolute means at most
the reciprocal of epsilon. Each internal pair has mean-gap plus variance-gap
at least epsilon. The minimum, over the two component permutations, of the
sum of absolute weight, mean and variance discrepancies is also at least
epsilon. Theorem 4 gives a universal positive constant c such that an
epsilon-standard pair with epsilon less than c differs by at least
epsilon to the power 67 in one of its first six raw moments.

The six orders are one through six; both zeroth moments equal one.
Equal component means with unequal variances are allowed. Internal coalescence,
where both means and both variances agree, is excluded by Definition 1.
The theorem does not require either total mixture to be isotropic. Its
quantitative exponent is 67; the intermediate exponent 66 belongs to Lemma 9.
The distinct-variance condition in Proposition 7 is not a hypothesis of
Theorem 4: Lemma 9 handles repeated variances by perturbation.

## Correspondence with the fixed-weight finite system

For real 0<p<1/2 put q=1-p, c=p/q and t=(c+1)x2. Let
Q(mu,w)=exp(mu*z+w*z²/2) be a formal series, allowing arbitrary real w.
The original finite sum F(r,ell) of Manole–Ho equation (2.2), for
1<=ell<=r, is the ell coefficient of

    E = p Q(x1,y1) + q Q(t-c*x1,y2+y3) - p Q(0,0) - q Q(t,y3).

Its constant coefficient is zero. The weighted-degree equation bounds the
ordinary sum of all four indices by ell, so the original r upper bounds
remove no coefficient terms. The positive alpha-count bound is exactly the
subtraction of one in Q(-c*x1,y2)-1.

Choose V=1+|y1|+|y2|+|y3|. Multiplication by Q(0,V) preserves zero coefficients
through degree six and gives strictly positive component variances. The
resulting actual mixtures are

    L = p N(x1,V+y1) + q N(t-c*x1,V+y2+y3),
    R = p N(0,V) + q N(t,V+y3).

Their raw moment difference at order ell is ell! times the corresponding
coefficient. When neither pair coalesces, apply a common invertible scaling
to bound all four variances by one. If the parameter lists differed modulo
permutation, sufficiently small positive epsilon would satisfy every
Definition 1 condition. Equality of moments through six then contradicts
Theorem 4. Since the fixed weights p and q differ, matching the lists forces
direct label matching and exactly x1=y1=y2=0.

## The coalesced branch

A positive two-component mixture matching one Gaussian through order four
must coalesce. Put d=mu1-mu2, D=v1-v2, a=q-p and b=pq>0. Its third and fourth
cumulants are

    k3 = b (a*d³ + 3*d*D),
    k4 = b ((3*a²-1)*d⁴/2 + 6*a*d²*D + 3*D²).

Gaussian matching sets both to zero. If d=0, the fourth identity forces D=0.
Otherwise the third gives D=-a*d²/3, and the fourth becomes
-b*(a²+3)*d⁴/6<0, a contradiction. Thus if either L or R coalesces, both
coalesce to the same Gaussian. Coalescence of R gives t=y3=0; equality of
the common means and variances gives x1=y1=y2=0.

This is a paper correspondence with an elementary treatment of a case
excluded by the cited theorem. The positive-weight result supplies no
conclusion for the separate polynomial extension to all real asymmetry
parameters. The pair-dependent choice of epsilon supplies no new uniform
inverse estimate or optimal statistical constant. The Lean consumer uses
its own algebraic proof; this note is not a Lean formalization of Theorem 4.
