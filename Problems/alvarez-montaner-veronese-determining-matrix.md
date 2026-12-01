---
slug: alvarez-montaner-veronese-determining-matrix
bibkey: alvarezmontaner2019generating
doi: 10.1016/j.laa.2019.08.008
url: https://arxiv.org/abs/1802.07096v2
triage: theorem
motivation_gids:
  - D5/S3/Quantum/Schatten/CompoundMatrices
---

# The spectrum of Àlvarez Montaner's Veronese determining matrix

## Problem

Àlvarez Montaner asks in §5, p. 15, “Are all the eigenvalues of the matrix
U different so U diagonalizes?” The matrix is defined in §4.3, p. 10.
Let \(p\) be prime and \(r,m\) positive integers satisfying \(r+1<m\). Write
\(d=m-r-1\). With one-based rows and columns the input is
\[
 M_{p,m}(k)=[z^k](1+z+\cdots+z^{p-1})^m,\qquad
 U_{ij}=M_{p,m}\bigl(r(p-1)+pi-j\bigr),\quad 1\le i,j\le d.
\]
Here \(M_{p,m}(k)\) counts \(m\)-tuples of digits in \(\{0,\ldots,p-1\}\)
with sum \(k\), or equivalently the monomial basis of the degree-\(k\)
piece of \(R[x_1,\ldots,x_m]/(x_1^p,\ldots,x_m^p)\). It is zero for
\(k<0\) and \(k>m(p-1)\). These integers are the entries of \(U\) over
\(\mathbb R\). The eigenvalue question concerns the roots of
\(\det(TI_d-U)\) in \(\mathbb C\).
[Matrix definition](https://arxiv.org/pdf/1802.07096v2#page=10) ·
[Author's question](https://arxiv.org/pdf/1802.07096v2#page=15) ·
[Issue #36847](https://github.com/the-omega-institute/trureturing/issues/36847)

The candidate theorem replaces \(p\) in the coefficient formula by an
arbitrary integer base \(b\ge2\) and permits \(m\ge2\), \(0\le r\le m-2\).
Its conclusion is that the \(d\) roots, counted with algebraic
multiplicity, can be written
\(\lambda_1>\lambda_2>\cdots>\lambda_d>0\) in \(\mathbb R\).
The prime case with \(r\ge1\) specializes to the twisted Veronese problem.
Composite \(b\) and \(r=0\) are parameters of the coefficient-matrix theorem.

## Motivation

Theorem 4.4 supplies a recurrence for the complexity sequence of the twisted
Veronese ring from the minimal polynomial of \(U\). A simple real spectrum
would give a real eigenbasis and identify the minimal and characteristic
polynomials. The characteristic polynomial would therefore supply the
recurrence of Theorem 4.4, even if the scalar sequence itself admits a
shorter recurrence. The proof uses determinants of minors as entries of
compound matrices. Their multiplication follows from Cauchy–Binet, as in
the frozen repository motivation.
[Theorem 4.4](https://arxiv.org/pdf/1802.07096v2#page=10) ·
[CompoundMatrices](../Blueprint/D5/S3/Quantum/Schatten/CompoundMatrices.md)

## Gap

The prior work on the full carries and Veronese matrices determines the
unrestricted spectrum. The published input selects a trailing principal
block. This selection requires a proof of nonsingularity and of strict
spectral ordering for that block. Perron–Frobenius at order one concerns
only the dominant eigenvalue. The route below obtains primitivity at
every compound order from strict positivity of specific minors.
[Bibliographic note and scope](../Library/Algebra/alvarezmontaner2019generating.md)

## Route

### Finite-grid factorization

Fix \(b,m\) as above and set \(g(z)=1+z+\cdots+z^{b-1}\),
\(c_k=[z^k]g(z)^m\) with the zero convention from the problem. Define
\[
 C_{ij}=c_{bi-j}\quad(1\le i,j\le m-1),\qquad
 U=C[I_r,I_r],\quad I_r=\{r+1,\ldots,m-1\}.
\]
The block formula follows from \(b(r+i)-(r+j)=r(b-1)+bi-j\).
In every minor below, list the row and column indices in increasing order.
A matrix is totally nonnegative if every such square minor has nonnegative
determinant.

For a set \(T\) of \(m+1\) distinct real nodes, define the divided difference
\[
 L_T(f)=\sum_{t\in T}\frac{f(t)}
   {\prod_{s\in T\setminus\{t\}}(t-s)}.
\]
Let \(S\) contain \(m+2\) nodes with least node \(a\), greatest node \(e\)
and an interior node \(u\). The two omissions at the ends give
\[
 L_{S\setminus\{u\}}(f)=
 \frac{u-a}{e-a}L_{S\setminus\{e\}}(f)+
 \frac{e-u}{e-a}L_{S\setminus\{a\}}(f).
\]
Indeed, writing \(Q_t=\prod_{s\in S\setminus\{t\}}(t-s)\), the coefficient
of \(f(t)\) in \(L_{S\setminus\{v\}}\) is \((t-v)/Q_t\), including the
zero coefficient at \(t=v\). The two displayed weights sum to one and
their weighted average of \(e,a\) is \(u\). Both weights are positive.

On a finite increasing list form the vector of divided differences over
all consecutive windows of \(m+1\) nodes, ordered by their starting
positions. Delete one node and express the new vector in terms of the old
one. A new window whose old positions are consecutive copies the old
window with the same start \(s\). The other new windows use old positions
\(s,\ldots,s+m+1\) with one interior position omitted. They take the positive
combination above of the old windows starting at \(s,s+1\). The old start
\(s\) strictly increases from row to row. Hence every supported column of
an earlier row is at most every supported column of a later row. A
nonzero term of a square minor must assign distinct columns to the rows,
so the assignment is strictly increasing and its permutation has positive
sign. Each deletion matrix is therefore totally nonnegative. For two
compatible rectangular matrices the minor of the product is the
Cauchy–Binet sum over increasing intermediate index sets of products of
the two minors, so the property survives a product of deletions.

Start with the integers in \([b(1-m),b(m-1)]\) and delete every
nonmultiple of \(b\), in any order. Let \(D\) be the product of the
deletion matrices, with columns indexed by the ending nodes of the fine
windows and rows by the ending nodes of the coarse windows. For an
equally spaced window \(T=\{t-mh,\ldots,t-h,t\}\) the denominator at
\(t-\ell h\) is \((-1)^\ell h^m\ell!(m-\ell)!\). Thus
\[
 L_T(f)=\frac{\nabla_h^m f(t)}{h^m m!},
 \qquad \nabla_h f(t)=f(t)-f(t-h).
\]
For \(1\le j\le m-1\) take \(F_j(t)=[z^t]z^j/(1-z)^m\) for integer \(t\),
using zero for negative \(t\). A backward difference of step \(h\) acts
on these coefficients by multiplication by \(1-z^h\). The vector on the
fine windows therefore has entry \(\delta_{tj}/m!\) at ending node \(t\).
The coarse window ending at \(bi\) has value
\[
 \frac{[z^{bi}]\, z^j(1-z^b)^m/(1-z)^m}{b^m m!}
   =\frac{c_{bi-j}}{b^m m!}.
\]
The fine windows ending at \(j=1,\ldots,m-1\) fit since
\(j-m\ge1-m\ge b(1-m)\) and \(j\le b(m-1)\). The coarse windows ending
at \(bi\), \(1\le i\le m-1\), fit since \(b(i-m)\ge b(1-m)\) and
\(bi\le b(m-1)\). Applying \(D\) to the fine vector for each \(F_j\)
gives \(D_{bi,j}=b^{-m}c_{bi-j}\). The resulting submatrix of \(D\)
has increasing row and column labels. Scaling its minors by the
corresponding positive powers of \(b^m\) proves total nonnegativity of
\(C\) and hence of \(U\).

### Determinant of the full matrix

Let \(V\) be the span of \(z,z^2,\ldots,z^{m-1}\) over \(\mathbb R\).
For formal series write \(\mathcal D_b(\sum_{n\ge0} a_nz^n)=
\sum_{n\ge0}a_{bn}z^n\). The map \(q\mapsto\mathcal D_b(qg^m)\) on \(V\)
has matrix \(C\) in the indicated basis. Indeed the input to
\(\mathcal D_b\) has no degrees below \(1\) or above \(bm-1\). The series
identity \(\mathcal D_b(A(z^b)B(z))=A(z)\mathcal D_b(B(z))\) follows by
comparing coefficients. Using \(1-z^b=(1-z)g(z)\) gives
\[
 \mathcal D_b\!\left(\frac{q(z)}{(1-z)^m}\right)
 =\frac{\mathcal D_b(q(z)g(z)^m)}{(1-z)^m}.
\]
For \(q=z^j\) the coefficients at all \(t\ge0\) are evaluations of
\[
 P_j(t)=\frac{\prod_{\ell=1}^{m-1}(t-j+\ell)}{(m-1)!}.
\]
The formula for \(t\ge j\) is the binomial coefficient from \((1-z)^{-m}\).
For \(0\le t<j\), the factor with \(\ell=j-t\) is zero. Thus \(P_j(0)=0\),
and the evaluation matrix at \(t=1,\ldots,m-1\) is lower triangular with
ones on its diagonal. These polynomials form a basis of the degree-at-most
\(m-1\) polynomials vanishing at zero. The map \(z^j\mapsto P_j\)
identifies \(C\) with the dilation \(P(t)\mapsto P(bt)\), because
coefficient decimation samples exactly the indices \(bt\). In the basis
\(t,t^2,\ldots,t^{m-1}\) this dilation has diagonal
\(b,b^2,\ldots,b^{m-1}\). In particular,
\[
 \operatorname{spec}(C)=\{b,b^2,\ldots,b^{m-1}\},\qquad
 \det C=b^{m(m-1)/2}>0.
\]

For the carries interpretation, let \(S\) be the sum of \(m-1\)
independent uniform base-\(b\) digits. Given incoming carry \(j-1\),
outgoing carry \(i-1\) means \(b(i-1)\le S+j-1\le bi-1\).
Equivalently, \(bi-j-S\) is a digit. Appending it gives a bijection
with the \(m\)-tuples counted by \(c_{bi-j}\). With incoming states as
rows, the full transition matrix is \(b^{-(m-1)}C^{\mathsf T}\).

### Principal minors and adjacent moves

In an invertible totally nonnegative matrix \(A\), a nonzero term in the
determinant gives a permutation of positive entries. If rows \(i<j\) of
this permutation are assigned columns \(v>u\), then
\(a_{iu}a_{jv}\ge a_{iv}a_{ju}>0\) by the corresponding two-by-two
minor. Exchanging an inverted pair of consecutive rows in the permutation
and iterating gives the identity assignment with all diagonal entries
positive.

Let \(J\) be the diagonal matrix with \(J_{ii}=(-1)^i\). For equal-size
index sets \(P,Q\), the complementary minor identity for an inverse gives
\[
 \det (JA^{-1}J)[P,Q]=\frac{\det A[Q^c,P^c]}{\det A}.
\]
To see the sign, put rows \(Q\) and columns \(P\) first in \(A\), each in
increasing order, followed by their complements. The top-left block of
the inverse of the permuted matrix is \(A^{-1}[P,Q]\). When the bottom-right
block \(A[Q^c,P^c]\) is invertible, block elimination gives the determinant
of this inverse block as the determinant of the bottom-right block divided
by that of the permuted matrix. If the bottom-right block is singular,
add a small scalar multiple of the identity to that block in the permuted
matrix and pass to the limit. The two reordering signs multiply to
\((-1)^{\sum P+\sum Q}\), which is canceled by the two factors of \(J\).
The empty minor has determinant one. Since \(\det A>0\),
\(JA^{-1}J\) is invertible and totally nonnegative. Its positive diagonal
gives positivity of every codimension-one principal minor of \(A\).
Repeating inside those principal submatrices proves positivity of every
principal minor, in particular \(\det U>0\).

For \(1\le i\le m-2\), the coefficient indices of \(C_{i,i+1}\) and
\(C_{i+1,i}\) are \((b-1)i-1\) and \((b-1)i+b\), respectively. Both belong
to \([0,m(b-1)]\) since the first is at least \(b-2\) and is smaller than
the second, which is at most \(m(b-1)-(b-2)\). Every integer in this
interval is a sum of \(m\) digits in \([0,b-1]\), by filling digits up
to \(b-1\) until the remainder fits one digit. Both adjacent entries are
therefore positive. The contiguous block \(U\) inherits this property.

More generally, suppose \(A\) is invertible and totally nonnegative,
\(u,v\) are adjacent indices with \(a_{uv}>0\), and \(S\) is a set of
other indices. We show that
\(\det A[S\cup\{u\},S\cup\{v\}]>0\). Restrict to the principal matrix on
\(S\cup\{u,v\}\), which is invertible by the principal-minor result.
Until \(S\) is exhausted, there is an extreme index \(j\) in \(S\)
because no index lies between \(u,v\). Eliminate \(j\) by the Schur
complement with positive pivot \(a_{jj}\). Every minor of the complement
equals the corresponding minor bordered by row and column \(j\) divided
by \(a_{jj}\), by subtracting multiples of the pivot row. Moving \(j\) to
the first row and column costs an even number of swaps because it is an
extreme in both. The complement is therefore totally nonnegative and
invertible, the latter by the same formula for its full determinant.

The designated adjacent entry stays positive. For \(j<u<v\) set
\[
 t=a_{jj},\quad \beta=a_{uj},\quad \gamma=a_{jv},\quad
 \delta=a_{ju},\quad e=a_{uu},\quad f=a_{uv}.
\]
We have \(te>\beta\delta\) from the principal minor on \(\{j,u\}\), and
\(\delta f\ge\gamma e\) from rows \(j,u\) and columns \(u,v\).
If \(\gamma=0\), then \(tf>\beta\gamma\) since \(t,f>0\).
If \(\gamma>0\), then \(\delta f\ge\gamma e>0\), so \(\delta>0\) and
\(t\delta f\ge t\gamma e>\gamma\beta\delta\). Canceling \(\delta\)
again gives \(tf>\beta\gamma\). The new entry is
\(f-\beta\gamma/t>0\). Transposition exchanges the orientation of \(u,v\),
and simultaneous reversal of row and column order exchanges the two
extremes. Both transformations preserve total nonnegativity and commute
with the pivot operation up to the indicated relabeling. Successive
bordered-minor formulas express the requested minor as a product of
positive pivots times the final positive entry.

### Spectrum of the block

For \(1\le k\le d\), form the \(k\)-th compound \(U^{(k)}\), indexed by
the increasing \(k\)-subsets of \(\{1,\ldots,d\}\), with entries
\(U^{(k)}_{I,J}=\det U[I,J]\). It is entrywise nonnegative and its diagonal
is positive. Moving one member of a \(k\)-subset by one step to a vacant
position yields positive entries in both directions, by the preceding
adjacent-minor result. These moves connect the subsets. Given an increasing
list, move the first member left to \(1\), then the second to \(2\), and so
on. For \(k=d\) the graph has one vertex. Any path can be extended by
diagonal loops to one common length at least \(1\) and at least the maximum
shortest-path length. The compound raised to that power is entrywise
positive, so the compound is primitive.

Order the roots \(\lambda_1,\ldots,\lambda_d\) of the characteristic
polynomial by nonincreasing modulus, retaining their algebraic
multiplicities. They are all nonzero since \(\det U>0\).
The matrix of the exterior power is the compound by the determinant
expansion of the exterior product. Triangularize \(U\) over \(\mathbb C\).
On the induced exterior basis in lexicographic order the exterior power
of an upper triangular matrix is upper triangular and has diagonal entries
\(\prod_{i\in I}\lambda_i\) for every \(k\)-subset \(I\). In the expansion
each chosen row index is at most its corresponding column index. Sorting
distinct chosen indices preserves this coordinatewise bound against the
increasing column list, since the first \(j\) columns already supply \(j\)
indices at most the \(j\)-th column index. For the diagonal entry the same
indices must have been chosen, so summing the inequalities forces equality
for every index. Its coefficient is the product of the diagonal entries.
Changing the basis of \(U\) induces a change of basis of its exterior power,
so these products account for the compound spectrum with algebraic
multiplicities.

Perron–Frobenius for a primitive nonnegative matrix gives a positive,
algebraically simple eigenvalue at the spectral radius and all other
eigenvalues have strictly smaller modulus. If
\(|\lambda_k|=|\lambda_{k+1}|\) for \(k<d\), the two labelled products
from \(\{1,\ldots,k\}\) and \(\{1,\ldots,k-1,k+1\}\) both attain the maximal
modulus in \(U^{(k)}\). Different values contradict strict dominance,
and equal values contradict algebraic simplicity. Thus the moduli strictly
decrease. At every order \(k\), the product of the first \(k\) roots attains
the spectral radius and hence is positive real. Taking successive ratios,
with the empty product equal to \(1\), gives
\(\lambda_1>\cdots>\lambda_d>0\). When \(d=1\) the same argument uses the
single positive diagonal entry.

## Falsifier

For the published question, a prime \(p\) and admissible \(m,r\) with
\(\gcd(\det(TI_d-U),(\det(TI_d-U))')\) of positive degree over
\(\mathbb Q\) would exhibit a repeated complex root. For the stronger
integer-base statement, any admissible triple with such a gcd or an exact
positive-root count below \(d\) would contradict the conclusion. A
displayed floating-point eigenvalue alone gives neither certificate.

## Evidence

Example 4.6 uses \(m=18,r=1,p=31\), hence \(d=16\). It reports the
conjugate pair
\(-2.634600279958723\cdot10^8\pm 2.351626510499541\cdot10^8\,\mathrm i\)
from MATLAB. Exact integer and rational arithmetic gives a Sturm
sequence of degrees \(16,15,\ldots,0\) whose signs at zero alternate
starting with \(+\) and whose signs at \(+\infty\) are all \(+\).
The variation difference is \(16-0=16\), and the last term is a nonzero
constant. Thus all 16 exact roots are positive and simple. The displayed
pair is a numerical artefact. The computation identifies the discrepancy,
without attributing it to a specific floating-point operation.
[Example 4.6](https://arxiv.org/pdf/1802.07096v2#page=12) ·
[Printed pair](https://arxiv.org/pdf/1802.07096v2#page=13)

The exact count can be reconstructed by starting with coefficient array
\((1)\) and convolving 18 times with the array of 31 ones, then reading
the coefficients at \(30+31i-j\). For the characteristic polynomial use
the Faddeev–LeVerrier recursion \(B_0=I_{16}\),
\(s_k=-\operatorname{tr}(UB_{k-1})/k\),
\(B_k=UB_{k-1}+s_kI_{16}\) for \(1\le k\le16\), giving
\(P(T)=T^{16}+s_1T^{15}+\cdots+s_{16}\). Starting with \(P,P'\), take
successive negative remainders over \(\mathbb Q\) and rescale each nonzero
new term by a positive factor to a primitive integer polynomial. The
signs at zero and \(+\infty\) are those of the constant and leading
coefficients, respectively. This computation covers the one published example.

The current one-thread Lean check against the pinned Mathlib artifacts
covers the finite-node omission identity and weak nonnegativity of its
weights, in temporary declarations `omittedDifference_blend` and
`blend_weights_nonnegative`. Each has axiom closure
`[propext, Classical.choice, Quot.sound]`. The frozen `CompoundMatrices`
module supplies `cauchyBinet`, `compoundMatrix`, `compoundMatrix_mul` and
`compoundMatrix_diagonal`. Its generic complex compound uses a classical
order on its index type, so a formalization must align that order with
the increasing minors used here. Pinned Mathlib's
`Matrix.charpoly_of_isUpperTriangular` gives the characteristic
polynomial from an upper triangular matrix's diagonal. Applying it
here requires an upper triangular compound lemma for those ordered minors
and a similarity argument. Pinned Mathlib also defines
`Matrix.IsTotallyNonneg` for square matrices and provides `submatrix`
for strictly monotone row and column maps.
[CompoundMatrices source](../D5/S3/Quantum/Schatten/CompoundMatrices.lean)

The repository's Perron–Frobenius supplier has
`Matrix.IsPrimitive.of_irreducible_pos_diagonal` and
`Matrix.exists_positive_eigenvector_of_primitive`.
Its `Matrix.eigenvalue_abs_le_perron_root` bounds the moduli of the
complex eigenvalues of an irreducible nonnegative real matrix. A
formal proof of the final step needs strict dominance at the positive
root and algebraic simplicity, in addition to those bounds.
[Primitivity](../D5/S3/Combinatorics/Graph/PerronFrobenius/MCMCSupplier/LinearAlgebra/Matrix/PerronFrobenius/Lemmas.lean) ·
[Positive eigenvector](../D5/S3/Combinatorics/Graph/PerronFrobenius/MCMCSupplier/LinearAlgebra/Matrix/PerronFrobenius/Primitive.lean) ·
[Modulus bound](../D5/S3/Combinatorics/Graph/PerronFrobenius/MCMCSupplier/LinearAlgebra/Matrix/PerronFrobenius/Dominance.lean)

## Triage

Theorem candidate for the single question in §5. The finite-grid proof
targets the entire family and gives the stronger positivity statement.
It gives individual eigenvalues as powers of \(b\) for \(C\), and their
strict order and sign for the selected block \(U\).

## ASSUMED-UNVERIFIED

The family-wide inference retains candidate status pending independent
review, in particular the transfer from the deletion matrices to the
selected block and from the adjacent minors to the compound spectra.
The finite-grid matrix factorization, dilation argument, principal and
adjacent minors, and compound Perron–Frobenius conclusion have no Lean
verification in this dossier. The source comparison covers the works
listed in the bibliographic note and leaves priority for the trailing
block open.
