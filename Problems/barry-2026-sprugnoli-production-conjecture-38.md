---
slug: barry-2026-sprugnoli-production-conjecture-38
bibkey: barry2026sprugnoligroup
doi: 10.37236/15613
url: https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i4p29/pdf
triage: theorem
motivation_gids:
  - D5/S1/Recurrence/Algebraic/BarryConjecture38.result
---

# Barry's Conjecture 38 on Sprugnoli production

## Problem

Conjecture 38 reads “If a lower-triangular matrix has a two-striped
production matrix of the form (10), with \(A(x)+B(x)\) even, then it is a
Sprugnoli matrix.” [Journal source, p. 27](https://www.combinatorics.org/ojs/index.php/eljc/article/download/v33i4p29/pdf#page=27)

Let \(K\) be a field and \(M\) an invertible lower-triangular matrix indexed
by \(\mathbb N\) in both dimensions. Write \(a_i,b_i,z_i\) for the coefficients
of \(A,B,Z\in K[[x]]\). With row and column indices starting at zero, (10) gives
\(P_{i,0}=z_i\). For \(j>0\), \(P_{i,j}=0\) if \(j>i+1\). Otherwise the entry
is \(a_{i+1-j}\) for odd \(j\) and \(b_{i+1-j}\) for even \(j\).
The source identity \(P=M^{-1}\overline M\) gives
\[
M_{n+1,j}=\sum_{i=0}^n M_{n,i}P_{i,j}
\]
for all \(n,j\). Assume \([x^{2r+1}](A+B)=0\) for every \(r\ge0\).

Definition 3 asks for \(g,f_1,f_2\in K[[x]]\) with \(g(0)\ne0\), each
\(f_i\) of order one, and \(f_2\in xK[[x^2]]\), such that for all \(n,m\ge0\),
\[
M_{n,2m}=[x^n]g(xf_2)^m,\qquad
M_{n,2m+1}=[x^n]gf_1(xf_2)^m.
\]

## Motivation

The assertion recovers the two entire column families from a local rule
for producing each successive row. Its parity condition distinguishes the
Sprugnoli form among two-striped productions.

## Gap

The article establishes necessity and states the sufficiency conjecture.
The preregistered literature check found related necessary conditions or
consequences in arXiv:2611.05673, 2612.09989, 2608.01497 and 2606.22070.
The search did not identify an exact proof in the checked sources.
[#43803](https://github.com/the-omega-institute/trureturing/issues/43803)

## Route

Let \(A_e,A_o\) denote the even and odd coefficient sections of \(A\), and
use the same convention for \(B,Z\). Put \(D(t)=A_e(t)B_e(t)+tA_o(t)^2\).
The right-inverse equation gives a nonzero diagonal, and the diagonal
production equations give \(a_0b_0\ne0\). The compositional inverse \(V\) of
\(t/D(t)\) yields \(H=V(x^2)\). Then \(H=x^2D(H)\), \(H\) is even, and
its quadratic coefficient is \(a_0b_0\). Set
\[
R=\frac{xA_e(H)}{1-xA_o(H)},\qquad
G=\frac{M_{0,0}}{1-x(Z_e(H)+RZ_o(H))}.
\]
The parity condition is \(B_o=-A_o\). It gives the second stripe equation
\(H=x(RB_e(H)+HB_o(H))\), while the definition of \(R\) gives
\(R=x(A_e(H)+RA_o(H))\). These equations and the equation for \(G\) give
the required row production for the columns \(GH^m,GRH^m\). The candidate
and \(M\) agree in row zero, so row induction identifies them in all rows.
The required series are \(g=G\), \(f_1=R\), and the coefficient shift
\(f_2=H/x\).

## Falsifier

A lower-triangular matrix with a finite right-inverse identity and the
stated stripe recurrence and parity, but without a triple satisfying
Definition 3, would refute the assertion. An indexing discrepancy with
the published (10) would invalidate the source correspondence.

## Evidence

The Lean owner is
`D5/S1/Recurrence/Algebraic/BarryConjecture38.lean`. Its
`production` definition encodes (10), `FollowsProduction` uses all
rows and columns with finite sums, and `IsSprugnoli` encodes
Definition 3. The theorem `result` supplies the triple and both
column formulas. [Library entry](../Library/RecurrenceAlgebraic/barry2026sprugnoligroup.md)

## Triage

Tier 1, `theorem`, resolution `Proved`. The admission basis is
`open-problem-resolution` under #43803. Declared utility is none.

### What the settlement shows

`D5/S1/Recurrence/Algebraic/BarryConjecture38.result` establishes the
sufficiency direction for every field, including characteristic two.
Coefficient sections and composition use no division by two. A right
inverse for the finite row products suffices for the invertibility
premise. Together with the journal's necessity direction on its stated
scope, the result completes the production characterization there.

## ASSUMED-UNVERIFIED

Worldwide publication priority remains unverified by the bounded
literature check.
