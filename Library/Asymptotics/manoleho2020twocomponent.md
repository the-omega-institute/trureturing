---
bibkey: manoleho2020twocomponent
authors: Tudor Manole; Nhat Ho
year: 2020
title: "Uniform Convergence Rates for Maximum Likelihood Estimation under Two-Component Gaussian Mixture Models"
doi: 10.48550/arXiv.2006.00704
url: https://arxiv.org/html/2006.00704v1
claim: "Equation (2.2) defines the fixed-weight asymmetric finite system; Proposition 2.2 and Appendix B.2 supply its nontrivial order-five witness."
strata_touched:
  - D5/S3/Analytic/Probability/ManoleHoFiniteSum
license: citation-only
triage: anchor
---

# The original asymmetric finite-sum system

## Verified locator

DOI: https://doi.org/10.48550/arXiv.2006.00704

Versioned primary text: https://arxiv.org/html/2006.00704v1

The source scope is arXiv:2006.00704v1, Section 2.1, equation (2.2),
Proposition 2.2 and Appendix B.2, equations (B.18)–(B.20).

## Source scope

Section 2.1 fixes a known weight p in (0,1/2), puts q=1-p and c=p/q,
and defines the asymmetric order using equation (2.2). The five coordinates
x1,x2,y1,y2,y3 are real. Nontriviality means that at least one of x1,y1,y2
is nonzero; x2 and y3 are unrestricted. The natural index bounds and all
factorial denominators are part of the source definition.

Proposition 2.2 proves that the order is at least six. Appendix B.2,
equations (B.18)–(B.20), gives the witness family

    (x1,x2,y1,y2,y3) = (0,0,s,-c*s,(1+c)*s/2),  s != 0.

Its first five source equations vanish. Under the exact coefficient
correspondence, its sixth equation equals p*(1-c²)*s³/192, which is nonzero
on the stated weight interval.

The paragraph following Proposition 2.2 reports the order-six equality on
the grid p=i/100 for 1<=i<=49 and states the equality on the whole interval
as a conjecture. This reports the status in the cited version. The older
six-moment identifiability supplier and the common-positive-variance
correspondence are described in
[the Kalai–Moitra–Valiant note](kalaimoitravaliant2010twogaussians.md).
No independent novelty claim for the interval conclusion follows from
the source's conjectural wording.

## Statistical boundary

Theorem 2.1(b) and Appendix B.1 use a weighted aggregate parameter loss.
The displayed Appendix B.2 witness has both location variables zero and
does not itself give a gap in absolute component separation. A claim about
that coordinate requires a different-separation construction and its own
probability-law and testing correspondence.
