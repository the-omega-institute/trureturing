---
bibkey: mondal2026channelmasking
authors: Mallika Mondal, Indu Bala, Debanjan Dey Sarkar, Swapan Rana, and Preeti Parashar
year: 2026
title: Masking of quantum channels in arbitrary dimension
doi: 10.48550/arXiv.2612.17255
url: https://arxiv.org/abs/2612.17255v1
claim: Equation (2) defines the common isometric masking of a channel family and Section IV asks about families without the identity channel.
strata_touched:
  - D5/S3/Quantum/EnvironmentRecords
license: citation-only
triage: anchor
---

## Source and scope

Mondal et al. define masking by a common bipartite isometry on channel
outputs, followed by either local partial trace. The two local channels
must each be independent of the family index on every common input.
Section IV asks how this condition generalizes to families without
the identity channel. Bai and Luo already characterize all families
with qubit outputs and give a sufficient population-agreement condition
in higher dimensions. [Mondal et al., Eq. (2) and §IV](https://arxiv.org/html/2612.17255v1) ·
[Bai–Luo, Theorem 1 and Appendix C.3](https://arxiv.org/html/2612.03461v1)

For a fixed basis copier, Cao et al. characterize the masked mixed
states by their common diagonal. Interior slices already realize
dimension $d^2-d$. The equality result below applies to every
bipartite isometric encoder. [Cao et al., Theorem 3.2](https://arxiv.org/html/2004.14572v1#S3.p16.1)

## Maximum hidden dimension and equality

Let $K$ be the real span of all Hermitian output differences between
channels evaluated on the same input. If an isometry masks the family
then $\dim K\le d^2-d$, where $d$ is the common finite output dimension.
Choose a code matrix of maximal rank. Its cross terms against any
other code matrix inject into the joint marginal range, forcing that
range to have dimension at least $d$.

At equality in the bound, the cross terms span the entire joint
marginal range. Using its Hermitian part and rescaling by the maximal
rank code matrix gives a commutative matrix algebra. The primitive
projections of that algebra give an orthonormal basis whose encoded
vectors have pairwise orthogonal supports on each share. Thus when
$\dim K=d^2-d$, maskability is equivalent to equality of the channels'
output populations in some orthonormal basis. The theorem permits
different nonunitary channels and nonunital channels. Every real
traceless Hermitian difference space can already be realized by
two sufficiently small perturbations of a full-rank replacer.
[Proof and Lean targets](https://github.com/the-omega-institute/trureturing-requests/issues/1975)

## Qutrits encoded into two qubits

For two qubit shares, a qutrit-output family is maskable exactly when
$K$ is real symmetric in one orthonormal basis. The two-qubit marginal
kernel is the span of the nine Pauli correlations. Its intersection
with the code operators is given by annihilating the orthogonal output
line. A maximally entangled orthogonal line gives the full five-dimensional
real symmetric traceless space in a suitable qutrit basis. Every other
line gives a two-dimensional logical Pauli plane, which is also real
symmetric in a suitable basis. The explicit real-state encoding gives
sufficiency. [Zhu's construction](https://arxiv.org/html/2010.07843#S5) ·
[Proof and Lean targets](https://github.com/the-omega-institute/trureturing-requests/issues/1975#issuecomment-7614436313)

## Complete classification at hidden dimension five

Let \(K\) be a five-dimensional real traceless Hermitian qutrit difference space, and put \(E=K^\perp\) in the real space of Hermitian matrices. A bipartite isometry masks \(K\) exactly when one of the following holds.

- \(E\) contains the full diagonal algebra in an orthonormal basis.
- \(E\) is spanned by the four rank-one effects of a POVM.
- \(K\) is the space of traceless real symmetric matrices in an orthonormal basis.

The optimal minimum dimension of each share is two in the third case, three when the first case holds and the third fails, and four in the remaining maskable case. The diagonal-algebra case uses ordinary basis copying. For rank-one effects \(Q_j=|v_j\rangle\langle v_j|\) summing to the identity, the encoding \(u\mapsto\sum_j\langle v_j,u\rangle|j\rangle|j\rangle\) gives both local observers the probabilities \(\operatorname{Tr}(Q_jX)\). The real-symmetric case uses the two-qubit code whose excluded line is maximally entangled.

### Necessity

Write \(W\) for the three-dimensional complex subspace of matrix representatives of the bipartite code. Its joint marginal image \(R\) is the span of \((MN^*,N^*M)\) for \(M,N\in W\), with the fixed transpose convention on the second output. The Hermitian adjoint range is the space of visible input observables. Its inclusion in the four-dimensional \(E\) gives \(\dim R\le4\). Rank three gives the diagonal algebra by the equality theorem above. At rank four the visible space equals \(E\).

Put a maximal-rank representative \(D\) in positive diagonal form on its square support block. The injective cross map \(F(M)=(MD^*,D^*M)\) has three-dimensional image. Its intersection with its adjoint has complex dimension at least two. Take an independent representative \(H\) there with Hermitian cross image, in addition to \(D\). The two Hermitian conditions force the two rectangular cross blocks of \(H\) to vanish and force \(H\) on the square support to be Hermitian and commute with \(D\). Any bottom-right block would contradict maximal rank. Diagonalize \(H\) within the eigenspaces of \(D\).

If the ratios \(H_{ii}/D_{ii}\) take at least three distinct values, the three joint images of \(D^2,DH,H^2\) are linearly independent equal diagonal pairs. Complete \(D,H\) to a code basis by \(M\). If \(F(M)\) lies in this three-space, \(M\) is diagonal. Otherwise choose its phase to make its cross image Hermitian modulo that three-space. The rectangular conditions again force all off-support cross blocks to vanish. Comparing the off-diagonal entries on the square support shows that \(M\) commutes with \(D\). Its cross image is therefore an equal pair. All of \(R\) consists of equal pairs, so \((MH^*,H^*M)\) forces commutation with \(H\) and \((MM^*,M^*M)\) forces normality. The code is simultaneously diagonalizable.

For a diagonal code, the squared moduli of its coordinates give a rank-one POVM spanning \(E\). A positive linear dependence can be eliminated by moving along the relation until one coefficient reaches zero. Repeating gives an independent subfamily of at most four effects summing to the identity after rescaling. Rank requires at least three. Three give a square isometric analysis map and therefore the diagonal algebra. Four give a POVM spanning \(E\).

When the ratios take exactly two values, their sectors give orthonormal representatives \(A,B\) with disjoint supports on each share. Choose a normalized third representative \(C\) orthogonal to both. The row support projections of \(A\) and \(B\) compress to \(\operatorname{diag}(1,0,p)\) and \(\operatorname{diag}(0,1,q)\), where \(p,q\) are the squared row norms of \(C\) in those sectors. If \(p+q<1\), these two matrices and the identity give the full diagonal algebra. The same holds if the column proportions differ from the row proportions. Otherwise \(p+q=1\), and the column proportions also equal \(p,q\). The representative \(C\) is supported on the two square blocks and their cross blocks. If \(p\) is zero or one, the code is the sum of a two-dimensional code in one sector and a separate logical line. The smaller code has at least two independent visible observables by the maximal-rank injection. Diagonalize a nonscalar one and combine its eigenbasis with the logical line.

For \(0<p<1\) the cross pairs \((CA,AC),(CB,BC)\) are independent by their nonzero disjoint column supports in the first components. Both pairs and their adjoints have zero sector traces, by orthogonality to \(A,B\). The independent diagonal pairs \((A^2,A^2),(B^2,B^2)\) span the other two directions of \(R\). Consequently the two cross pairs span a subspace closed under adjoints. Write the adjoint of \((CA,AC)\) as a combination of the two cross pairs. If either off-diagonal block of \(C\) is nonzero, inspection of the opposite off-diagonal block in the two components forces the coefficient of \((CA,AC)\) to vanish. Its adjoint is thus a nonzero multiple of \((CB,BC)\), which forces both diagonal blocks of \(C\) to vanish. In the other case \(C\) is block diagonal. Each cross pair then equals its adjoint up to an independent phase on its sector. The two Hermitian cross conditions within each sector give a normal block commuting with the relevant \(A\) or \(B\). This reduces to the jointly diagonal case already settled.

For block-off-diagonal \(C\), the pair \((CC^*,C^*C)\) is block diagonal and must therefore equal \(p(A^2,A^2)+q(B^2,B^2)\), by its sector traces. With \(D_C=\sqrt p\,A+\sqrt q\,B\), write \(C=D_CU\) with \(U\) unitary and commuting with \(D_C\). Dividing the marginal pairs by \(D_C^2\) reduces the code span to the two sector projections \(P,Q\) and the off-diagonal unitary \(U\). The joint image is spanned by \((P,P),(Q,Q),(U,U),(UP,PU)\). Its equal-pair subspace has dimension three because \([U,P]\ne0\). Thus the adjoint of \((U,U)\) lies in that equal-pair subspace. Since \(U\) is off-diagonal, \(U^*\) is a phase multiple of \(U\). A phase rotation makes \(U\) a Hermitian unitary that swaps the two sectors. Writing \(V\) for the off-diagonal unitary, commutation with \(D_C\) gives \(\sqrt p\,AV=\sqrt q\,VB\). Taking squared Hilbert–Schmidt norms gives \(p=q=1/2\). The encoder is the symmetric two-qubit subspace tensored with a fixed bipartite spectator state. A logical orthonormal basis of its qubit matrix representatives is \(I/\sqrt 2,iZ/\sqrt 2,iX/\sqrt 2\), where \(X,Z\) are the Pauli matrices. Both Gram matrices are \(I/2\) for each basis state, and the cross-products of different representatives are skew Hermitian. This hides the whole real-symmetric traceless space, which has dimension five and is the entire kernel.

The size lower bounds also cover encoders with unequal share dimensions. A one-dimensional share leaves the other isometric, so the kernel is zero. If one share has dimension two, rank three is impossible by its three orthogonal local supports. At rank four the maximal matrix rank must be two. Rank one would make the independent Hermitian cross representative proportional to the maximal-rank one. The two ratio sectors both have size one. Taking the dimension-two share first, we can write \(A=E_{11}\), \(B=E_{22}\) and \(C=\left(\begin{smallmatrix}0&x&u\\y&0&v\end{smallmatrix}\right)\), where \(u,v\) are the exterior columns. Neither cross pair \((CA^*,A^*C)\), \((CB^*,B^*C)\) can vanish. If the first vanished, \(B,C\) would have a fixed first share and orthogonal second shares. Their logical two-plane would contribute four visible directions, and \(A\) would add a fifth by the first share. The second pair is treated by interchanging \(A,B\). The two nonzero cross pairs are independent by disjoint column support in their first components and disjoint row support in their second components. Together with the two diagonal pairs they span \(R\). Their second components have rows in the first two coordinates, so adjoint invariance also confines their columns there. This forces \(u=v=0\) and reduces to the off-diagonal two-qubit case. Thus a dimension-two share forces the real-symmetric criterion. Finally, when the real-symmetric and diagonal-algebra criteria both fail, the necessity proof forces a diagonal encoder of rank four. It uses at least four coordinates on each share to supply four independent rank-one effects.

### Generic and explicit obstructions

Outside the diagonal-algebra case, the necessity proof gives orthogonal input lines \(x,y\) with zero cross entry for every observable in \(E\), and a nonconstant observable diagonal in a basis containing these lines. In the two-ratio case use its two local support sectors. In the four-effect case split the four coordinates into pairs. A three-dimensional analysis image in four dimensions intersects each coordinate two-plane, giving the two lines. The sum of the first two effects distinguishes them.

The diagonal-algebra locus has real dimension at most \(6+5=11\) in the Grassmannian of traceless three-planes in eight dimensions. For the other locus, choose the orthogonal lines (dimension six), a traceless diagonal observable line (dimension one), and the remaining two-plane in the five-dimensional quotient of traceless matrices with zero cross entry (dimension six). Thus maskable spaces lie in a closed exceptional set of dimension at most thirteen in a fifteen-dimensional Grassmannian. A generic five-dimensional space is unmaskable. Generic failure also avoids the embedded-qubit obstruction, which has dimension at most \(4+6=10\) by imposing scalar compression on a chosen qubit plane.

An explicit family contains every traceless coordinate diagonal and one Hermitian coherence line on each edge. Make the \(12\) and \(23\) lines real by changing vertex phases and write \(\theta\) for the remaining \(13\) phase modulo \(\pi\). It is maskable exactly at \(0\) and \(\pi/2\). Equal local Gram matrices of the code basis turn the three coherence tests into a relation \(AB=-e^{2i\theta}BA\) between two Hermitian involutions. Conjugating twice forces \(e^{4i\theta}=1\). The first phase uses anticommuting involutions and two-dimensional shares. The second uses commuting involutions with four nonzero character sectors, giving a four-outcome rank-one POVM and requiring both shares to have dimension at least four. In particular \(e^{i\theta}=(3+4i)/5\) is a rational unmaskable example.

For every phase in this family there is no fully hidden logical qubit. The three Hermitian coherence generators in \(E\) have eigenvalues \(-1,0,1\), with three distinct coordinate kernel lines. Scalar compression to an embedded qubit would have to be zero by interlacing. A totally isotropic two-plane for each generator must contain its kernel line, which cannot hold for all three. [Source question, §IV](https://arxiv.org/html/2612.17255v1#S4) · [Proof and Lean request](https://github.com/the-omega-institute/trureturing-requests/issues/1975)
