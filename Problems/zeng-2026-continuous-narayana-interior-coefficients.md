---
slug: zeng-2026-continuous-narayana-interior-coefficients
bibkey: zeng2026continuous
doi: 10.48550/arXiv.2610.19548
url: https://arxiv.org/html/2610.19548v3
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/NarayanaStrip/CiglerStripProduct.result
---

# An all-coefficient formula for Zeng's continuous Narayana Hankel minors

## Problem

Jiang Zeng, *Continuous Narayana Interpolations: Hankel Total Positivity and
Log-Convexity Preservation*, arXiv:2610.19548v3, §9, “Concluding remarks and
further directions,” printed p. 21, asks for “an explicit coefficientwise-positive
formula for their interior coefficients.” The antecedent is the normalized
arbitrary-order Hankel minor in Theorem 4.1. Within that theorem's broader
Jacobi setting, this dossier treats the §9 question for the original Gegenbauer
sequence and every associated Jacobi tail, giving an all-coefficient identity.
[Paper §9](https://arxiv.org/html/2610.19548v3#S9.p3) ·
[Source note](../Library/Algebra/zeng2026continuous.md) ·
[Issue #36689](https://github.com/the-omega-institute/trureturing/issues/36689)

The intended mathematical owner is
`D5/S3/Combinatorics/Hankel/ContinuousNarayana` in the namespace
`D5.S3.Combinatorics.Hankel.ContinuousNarayana`. The formal source is to use
\(\mathbb R[X]\), with every finite row and column selection represented by
an increasing `Fin` embedding and every index beginning at zero.

For real \(\theta\geq0\) and natural tail index \(r\), define

\[
\rho_\theta(h)=
\begin{cases}
2/(1+\theta),&h=1,\\[2pt]
\dfrac{h(h+2\theta-1)}{(h+\theta-1)(h+\theta)},&h\geq2,
\end{cases}
\qquad
b_h=\rho_\theta(r+h)\quad(h\geq1).
\]

For \(d\geq1\), let \(J_{b,d}\) be the matrix in
\(\operatorname{Matrix}(\operatorname{Fin}d)(\operatorname{Fin}d)\mathbb R[X]\)
whose zero-based entry is

\[
(J_{b,d})_{ij}=
\begin{cases}
1+X,&i=j,\\
1,&j=i+1,\\
Xb_i,&i=j+1,\\
0,&\text{otherwise}.
\end{cases}
\]

Write \(L\) for the same matrix on all natural indices. The lower entry
\(Xb_i\) belongs to the edge with upper endpoint \(i\). Deleting the first
\(r\) original vertices and relabelling gives \(b_h=\rho_\theta(r+h)\). Set

\[
P_n^{(\theta,r)}
  =\left(J_{b,\lfloor n/2\rfloor+1}^{\,n}\right)_{00}
  \in\mathbb R[X].
\]

Every truncation containing vertices \(0,\ldots,\lfloor n/2\rfloor\) gives
the same entry because a tridiagonal path from zero to zero in \(n\) steps
never reaches above \(\lfloor n/2\rfloor\). This is the finite form of Zeng's (3.3) and
(3.5), where \(P_n^{(\theta,r)}\) is the (0,0) entry of the corresponding
semi-infinite Jacobi power. At \(r=0\), the paper also identifies it with
the original row polynomial
\[
P_n^{(\theta,0)}(X)=
\sum_{j=0}^n \binom nj
 \frac{(\theta+1)_n}{(\theta+1)_j(\theta+1)_{n-j}}X^j.
\]

Let \(m\geq1\), \(M\in\mathbb N\), and take increasing embeddings
\[
I,J:\operatorname{Fin}m\hookrightarrow_o\operatorname{Fin}(M+1)
\]
for matrices on \(\{0,\ldots,M\}\). Every finite increasing tuple of
natural indices is represented this way after choosing \(M\). Define

\[
D_{I,J}^{(\theta,r)}
 =\det\left[
  P_{\,I(a).{\rm val}+J(b).{\rm val}}^{(\theta,r)}
 \right]_{a,b:\operatorname{Fin}m}
 \in\mathbb R[X],
\quad
c=\binom m2,
\quad
N=\sum_{a:\operatorname{Fin}m}I(a).{\rm val}
  +\sum_{b:\operatorname{Fin}m}J(b).{\rm val}.
\]

The working identity gives a polynomial
\(F_{I,J}^{(\theta,r)}\in\mathbb R_{\geq0}[X]\) with

\[
D_{I,J}^{(\theta,r)}=X^cF_{I,J}^{(\theta,r)}
\quad\text{and}\quad
[X^q]F_{I,J}^{(\theta,r)}
=\mathcal S_{I,J}^{(\theta,r)}(q)
\quad(q\in\mathbb N),
\]

where \(\mathcal S(q)\) is the second scalar sum in (D). By Theorem 4.1,
\([X^q]F=0\) for \(q>N-2c\), and the same construction includes the two
extreme coefficients from Theorem 4.1.

## Motivation

Zeng's Theorem 3.2 already proves coefficientwise Hankel total positivity for
all \(\theta\geq0\), every tail \(r\geq0\), and every order. Theorem 4.1
proves \(D_{I,J}=X^cF_{I,J}\), \(F_{I,J}\in\mathbb R_{\geq0}[X]\), the
palindromicity
\[
F_{I,J}(X)=X^{N-2c}F_{I,J}(X^{-1}),
\]
and the equal endpoint value
\[
F_{I,J}(0)=[X^{N-2c}]F_{I,J}
=\left(\prod_{h=1}^{m-1}b_h^{m-h}\right)
\frac{\prod_{a<b}(I(b).{\rm val}-I(a).{\rm val})
                 (J(b).{\rm val}-J(a).{\rm val})}
     {\prod_{h=0}^{m-1}(h!)^2}>0.
\]

The source's equation (4.3) is a finite Cauchy–Binet sum of output minors.
The scalar expansion below evaluates every factor in that sum.
The frozen Cigler strip result motivates the use of continuants and transfer
matrices with Narayana weights in a separate bounded path problem.
[Theorem 4.1](https://arxiv.org/html/2610.19548v3#S4.Thmtheorem1) ·
[Cigler strip dossier](cigler-narayana-strip-product.md)

## Gap

The source poses the coefficient formula as an open question. The working
argument below derives it by expanding (4.3) into scalar weights. The
local frozen-state catalog has no entry for the all-coefficient identity.
A scoped kernel check of the complete statement and its axiom closure
remain to certify.

## Route

The following definitions give the complete finite sum. Every product and sum
is finite. An empty product is \(1\), and a sum over no choices is \(0\).

**Reference continuants.** Put
\[
a_h=
\begin{cases}
\rho_\theta(h),&0\leq\theta<1,\\
1,&\theta\geq1,
\end{cases}
\qquad h\geq1.
\]
Let \(E_0=1\). For \(n\geq1\), define
\[
E_n=
\begin{cases}
1+X^n,&\theta=0,\\[2pt]
\displaystyle\sum_{d=0}^n
\binom nd\frac{(\theta)_d(\theta)_{n-d}}{(\theta)_n}X^d,
  &0<\theta<1,\\[10pt]
\displaystyle\sum_{d=0}^nX^d,&\theta\geq1,
\end{cases}
\qquad
e(n,d)=[X^d]E_n,
\]
Explicitly, \(e(0,0)=1\), and \(e(n,d)=0\) for \(d>n\). At \(\theta=0\)
and \(n>0\), the coefficient is one for \(d=0,n\) and zero otherwise.
For \(0<\theta<1\) and \(0\leq d\leq n\) it is the displayed binomial
ratio. For \(\theta\geq1\) every in-range coefficient is one. Here
\((\theta)_0=1\) and
\((\theta)_d=\theta(\theta+1)\cdots(\theta+d-1)\). The first branch is
the \(\theta=0\) limit. There \(b_1=2\) only for \(r=0\), and all other
positive edge indices have weight one. Thus \(C(0,n)=E_n\) for \(r=0\),
whereas \(r+s>0\) gives \(C(s,n)=1+X+\cdots+X^n\). At \(\theta=1\) every
weight is one, so all defects vanish. For \(\theta>1\) the same
all-ones reference dominates the actual weights.

**Interval factor.** For \(s,n\in\mathbb N\), let
\[
C(s,n)=\det\left[
L_{s+p,s+q}
\right]_{p,q:\operatorname{Fin}n},
\qquad C(s,0)=1.
\]
This is the continuant on vertices \(s,s+1,\ldots,s+n-1\). Let
\(\mathcal M(s,n)\) be the finite set of subsets
\[
A=\{e_1<\cdots<e_d\}\subseteq\{e\in\mathbb N:s<e<s+n\}
\]
with \(e_{j+1}\geq e_j+2\). Set \(u_0=s\) and \(u_j=e_j+1\). The
telescoping identity iterated on the suffix is

\[
C(s,n)=
\sum_{A\in\mathcal M(s,n)}
X^{|A|}
E_{s+n-u_d}
\prod_{j=1}^{d}
\left[
(a_{e_j-u_{j-1}}-b_{e_j})
E_{e_j-u_{j-1}-1}
\right].
\tag{A}
\]

For \(A=\varnothing\), the summand is \(E_n\). Each defect in (A) is a
nonnegative scalar. This is the matching form of the source's Lemma 2.1,
equation (2.4).

**Tridiagonal minor peeling.** For equally sized finite subsets
\(R,S\subseteq\mathbb N\) in increasing order, define \(Q_b(R,S)\) recursively.
The empty pair has value \(1\). Write \(x=\min R\) and \(y=\min S\).

- If \(x<y\), the value is \(0\) when \(y>x+1\). When \(y=x+1\), remove
  \(x\) and \(y\) and multiply by \(1\).
- If \(x>y\), the value is \(0\) when \(x>y+1\). When \(x=y+1\), remove
  \(x\) and \(y\) and multiply by \(Xb_x\).
- If \(x=y\), let \(q\geq1\) be the largest length for which
  \(x,x+1,\ldots,x+q-1\) occur at the start of both sets. Remove this common
  run and multiply by \(C(x,q)\).

Then the oriented minor of the infinite tridiagonal matrix on rows \(R\) and
columns \(S\) equals \(Q_b(R,S)\). The definition on `Fin` embeddings
uses `Fin.val` for the displayed natural indices and uses the empty
determinant convention at size zero.

**Output matrices and chains.** Let
\[
O_M[a,k]=\left(J_{b,M+1}^{\,a}\right)_{0k},
\qquad a,k\in\{0,\ldots,M\}.
\]
For \(1\leq h\leq M\), let \(T_{h-1}\) be the \((h+1)\)-by-\((h+1)\)
matrix whose row zero is \((1,0,\ldots,0)\), and whose row \(i+1\) is row
\(i\) of \(L\) restricted to columns \(0,\ldots,h\). Put
\[
B_h=\operatorname{diag}(I_{M-h},T_{h-1}).
\]
The recurrence \(O_h=\operatorname{diag}(1,O_{h-1})T_{h-1}\) gives
\[
\det O_M[I,K]
=\sum_{\substack{X_0=I,\ X_M=K\\
X_h\subseteq\{0,\ldots,M\},\ |X_h|=m}}
\prod_{h=1}^{M}\det B_h[X_{h-1},X_h].
\tag{B}
\]
All `Fin m` row and column embeddings in (B) are increasing and zero-based.
To evaluate a factor of (B), first compare the selected rows and columns in
the identity block of indices \(i<M-h\). A mismatch gives zero. Delete
matching identity selections and translate the remaining indices by
\(-(M-h)\). If row zero of \(T_{h-1}\) is selected without column zero,
give zero. If row zero is selected with column zero, delete that pair.
If row zero is absent, keep all selected columns, including column zero
if present. Translate every remaining \(T\)-row \(i>0\) to Jacobi row
\(i-1\), keep the surviving column indices, and apply \(Q_b\).
For \(M=0\), the sole chain is available exactly when
\(I=K\).

**Hankel contraction.** For \(k\geq0\), set
\[
d_k=X^k\prod_{h=1}^{k}b_h.
\]
Reversing a tridiagonal path gives, term by term without division,
\[
(L^n)_{k0}=d_k(L^n)_{0k}.
\]
Therefore
\[
D_{I,J}^{(\theta,r)}
=\sum_{\substack{K\subseteq\{0,\ldots,
 \min(\max_{a:\operatorname{Fin}m}I(a).{\rm val},
      \max_{b:\operatorname{Fin}m}J(b).{\rm val})\}\\|K|=m}}
\left(\prod_{k\in K}d_k\right)
\det O_M[I,K]\,\det O_M[J,K].
\tag{C}
\]
This is the source's Proposition 2.4 and equation (2.8) followed by
Cauchy–Binet. The upper bound on \(K\) is valid because
\(O_M[a,k]=0\) for \(k>a\).

**Actual coefficient sum.** Choose a height set \(K\) as in (C), then one
chain from \(I\) to \(K\) and one chain from \(J\) to \(K\), each as in (B).
Discard the pair if any factor hits a zero rule. Record each forced lower
step \(Xb_x\) and each interval factor \(C(s,n)\), keeping occurrences
distinct even when their indices coincide. For each interval choose one
matching \(A=\{e_1<\cdots<e_d\}\in\mathcal M(s,n)\), then choose degrees
\[
v_0\in\{0,\ldots,s+n-u_d\},
\qquad
v_j\in\{0,\ldots,e_j-u_{j-1}-1\}\quad(1\leq j\leq d).
\]
The interval choice has exponent and scalar weight
\[
\eta(A,\mathbf v)
=|A|+v_0+\sum_{j=1}^{d}v_j,
\]
\[
\omega(A,\mathbf v)
=\left(\prod_{j=1}^{d}(a_{e_j-u_{j-1}}-b_{e_j})\right)
 e(s+n-u_d,v_0)
\prod_{j=1}^{d}e(e_j-u_{j-1}-1,v_j).
\]
For a chain pair \(\Gamma=(\Gamma_I,\Gamma_J)\), let
\(\lambda(\Gamma)\) be the number of forced lower steps and let
\(L(\Gamma)\) be the list of their upper endpoints with repetitions. A
complete choice \(\Xi=(K,\Gamma,(A,\mathbf v)_{\text{interval occurrences}})\)
has
\[
\operatorname{exp}(\Xi)
=\sum_{k\in K}k+\lambda(\Gamma)
 +\sum_{\text{interval occurrences}}\eta(A,\mathbf v),
\]
\[
\operatorname{wt}(\Xi)
=\left(\prod_{k\in K}\prod_{h=1}^{k}b_h\right)
\left(\prod_{x\in L(\Gamma)}b_x\right)
\prod_{\text{interval occurrences}}\omega(A,\mathbf v).
\]
Then the all-coefficient identity is

\[
[X^\ell]D_{I,J}^{(\theta,r)}
=
\sum_{\substack{\Xi\text{ as above}\\\operatorname{exp}(\Xi)=\ell}}
\operatorname{wt}(\Xi),
\qquad
[X^q]F_{I,J}^{(\theta,r)}
=
\sum_{\substack{\Xi\text{ as above}\\\operatorname{exp}(\Xi)=q+c}}
\operatorname{wt}(\Xi).
\tag{D}
\]

**Proof of the scalar expansion.**

1. Lemma 3.1 identifies the leading continuants of \(\rho_\theta\) for
   \(0\leq\theta<1\). For the constant reference the recurrence
   \(E_{n+2}=(1+X)E_{n+1}-XE_n\), with \(E_0=1\) and \(E_1=1+X\),
   gives the geometric sum by induction. All \(e(n,d)\) are nonnegative.
   For \(h\geq2\),
   \(\rho_\theta(h)-1=\theta(1-\theta)/((h+\theta-1)(h+\theta))\).
   Also \(\rho_\theta(1)-\rho_\theta(2)=
   2(1-\theta)/((\theta+1)(\theta+2))\).
   The denominators here are positive. For \(0\leq\theta<1\) these
   identities give nonincreasing \(\rho_\theta\), and for \(\theta\geq1\)
   they and the first-edge formula give \(0<b_h\leq1\). Thus \(a\) is
   nonincreasing and \(a_{e-u}\geq a_e\geq b_e\) for \(0\leq u<e\).
2. For an interval with start \(u\) and exclusive end \(v\), the
   right-to-left edge replacements of Lemma 2.1 give
   \[
   C(u,v-u)=E_{v-u}
   +\sum_{e=u+1}^{v-1}X(a_{e-u}-b_e)\,E_{e-u-1}\,
        C(e+1,v-e-1).
   \]
   The signed matching expansion of a continuant is affine in each
   edge weight. Terms using edge \(e\) split after removing its two
   incident vertices, with reference weights to their left and actual
   weights to their right. Replacing \(a_{e-u}\) by \(b_e\) changes
   those terms by the displayed defect times \(X\). The next reference
   starts at \(e+1\), so the next chosen edge is at least \(e+2\).
   Each nonempty matching has a unique first edge and remaining
   matching, which proves (A) by induction on the interval length.
3. For \(x<y\), the first row has at most the first selected column
   nonzero, and for \(x>y\) the first column has at most the first
   selected row nonzero. The entry in either case is at the minor's
   position \((0,0)\), hence has positive Laplace sign. When \(x=y\)
   and the maximal common run has length \(q\), both remaining minima
   are at least \(x+q\) if anything remains. At least one is at least
   \(x+q+1\). The distance to the last run index \(x+q-1\) then kills
   the lower-left block if the gap is in the rows and the upper-right
   block if it is in the columns. Either block-triangular factorization
   splits off \(C(x,q)\).
4. Tridiagonality gives \(O_h[a,k]=0\) for \(k>a\), and paths from
   zero of length \(a\leq h\) stay within the truncation. In the
   bordered transfer the top row is the unit row at zero. Row \(a>0\)
   multiplies the preceding output row \(a-1\) by the first \(h\)
   rows of \(L\), which suffices by the support bound. Iteration
   gives \(O_M=B_1\cdots B_M\) in increasing factor order.
   Repeated Cauchy–Binet gives (B). An identity-block mismatch gives a
   zero selected row or column. Equal selections give a leading
   identity determinant. Expanding a selected border row uses the
   \((0,0)\) entry when present, with positive sign.
5. For a path from zero to \(k\), the number of up crossings minus
   down crossings on edge \(h\) equals \(\mathbf 1_{h\leq k}\).
   Reversal exchanges up and down crossings and preserves level steps.
   Each reversed weight therefore equals the forward weight times \(d_k\)
   by multiplication of nonnegative integer powers, including when
   weights vanish. Matrix multiplication gives the finite Hankel
   factorization \(O_M\operatorname{diag}(d_0,\ldots,d_M)O_M^{\mathsf T}\).
   Cauchy–Binet yields (C), since a selected height above the maximum of
   either tuple gives a zero output column for that tuple.
6. Substituting (A) and the peeling rules in (B) and (C) gives one
   monomial \(\operatorname{wt}(\Xi)X^{\operatorname{exp}(\Xi)}\)
   for each complete choice, with multiplicities preserved. Its weight
   is nonnegative. The increasing heights \(k_0<\cdots<k_{m-1}\)
   satisfy \(k_i\geq i\), so \(\operatorname{exp}(\Xi)\geq c\).
   Subtract \(c\) from each exponent to obtain \(F\) in \(\mathbb R[X]\)
   with \(D=X^cF\). Taking coefficients gives both identities (D).
   Theorem 4.1 gives exact normalized degree \(N-2c\).

## Falsifier

An exact mismatch in any coefficient of (D) against the determinant built from
the Jacobi moments \(P_n^{(\theta,r)}\) refutes the identity. In particular,
the coefficient of \(X^4\) in the order-three example below checks the
interior coefficient of \(F\) at \(X^1\).

## Evidence

The pinned D5 module `D5/S3/Quantum/Schatten/CompoundMatrices` supplies
the root declaration `cauchyBinet` over any commutative ring. Its
intermediate subsets use the increasing embeddings from
Mathlib's `Finset.orderEmbOfFin`. The local Lean source under the intended
owner uses that theorem for the two matrix contractions and the
Mathlib polynomial coefficient interface for degree selection.

The exact rational check with Python 3.14.3 compared the scalar formula
against signed permutation determinants of the literal matrices. It tested
\(\theta\in\{0,1/7,1/2,9/10,1,2,7/2\}\), tails
\(r\in\{0,1,3\}\), interval starts \(0,\ldots,5\), interval lengths
\(0,\ldots,6\), and all equal-size nonempty row and column subsets of
\(\{0,1,2,3,4\}\) at orders \(1,\ldots,5\). The exact counts were
882 interval checks, 5271 tridiagonal-minor checks, 5271 output-minor checks,
and 5271 Hankel checks. Every compared coefficient vector matched and every
formula coefficient was nonnegative.

For a compact reproducible arithmetic check, take \(\theta=1/2\), \(r=0\).
Then
\[
b_1=4/3,\quad b_2=16/15,\quad b_3=36/35,\quad b_4=64/63,
\qquad
E_2=1+\frac23X+X^2.
\]
For \(I=(0,1,2)\), \(J=(0,1,4)\), one has \(c=3\) and the only allowed
height set is \(K=(0,1,2)\). The unit diagonal of \(O_4\) gives
\(\det O_4[I,K]=1\) and \(\det O_4[J,K]=O_4[4,2]\).
The length-four paths from zero to two have either two level steps and
two up steps, or one down step and three up steps. The first case
contributes \(6(1+X)^2\). In the second case the down step crosses
edge 1, 2 or 3, once for each of the three possible paths. Thus
\[
O_4[4,2]=6(1+X)^2+X(b_1+b_2+b_3)
\quad\text{and}\quad
F_{I,J}^{(1/2,0)}=b_1^2 b_2 O_4[4,2].
\]
Substitution gives
\[
F_{I,J}^{(1/2,0)}
=\frac{512}{45}+\frac{1024}{35}X+\frac{512}{45}X^2,
\qquad
D_{I,J}^{(1/2,0)}=X^3F_{I,J}^{(1/2,0)}.
\]
The symbolic 2-by-2 check with \(I=(0,1)\), \(J=(0,3)\) gives
\[
F_{I,J}=3b_1+(6b_1+b_1^2+b_1b_2)X+3b_1X^2.
\]
At \(\theta=1/2,r=0\), this is
\(4+\frac{56}{5}X+4X^2\).

## Triage

The theorem-level target is the pair of identities (D) for the literal
Jacobi moment minors and their normalization. The working argument
derives (D) using Zeng's reference continuants and factorization.
The local `InteriorCoefficients` module expresses the scalar choices as a
list of degree–weight pairs. The declarations `coeff_zengHankelMinor` and
`coeff_normalizedHankelMinor` target every raw and normalized coefficient.
The degree bound and termwise sign are stated in
`hankelTerms_degree_and_nonneg`, and
`zengHankelMinor_eq_X_pow_mul_normalized` states the polynomial factorization.
[Local coefficient source](../D5/S3/Combinatorics/Hankel/ContinuousNarayana/InteriorCoefficients.lean)

At \(r=0\), `hankelMoment_eq_zengRow` identifies each Jacobi moment with
the explicit row polynomial in (1.1)–(1.2) for \(\theta\geq0\). The edge
sequences in the two modules agree definitionally. Applying the row
identity at \(n=I(i)+J(j)\) gives equality of the matrices and hence of
their determinants. The raw and normalized coefficient identities apply
to this determinant with the same list of degree–weight pairs and the
exact factor \(X^{\binom{k}{2}}\). For \(r>0\), the matrix uses the associated
Jacobi moments in (3.5). Equal degree–weight pairs retain their multiplicity.
[Original row application](../Blueprint/D5/S3/Combinatorics/Hankel/ContinuousNarayana/InteriorCoefficients.md)

## ASSUMED-UNVERIFIED

Publication priority remains unverified. The literature screen covers the
cited revision, the local catalogs and the close prior work listed in the
source note. The special case \(\theta=0,r=0\) already has a positive
formula in Li, Li, Yang and Zhang, Theorem 4.2.
[Source note](../Library/Algebra/zeng2026continuous.md#related-formulas)
