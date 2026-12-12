---
bibkey: tong2026freezingimaginarity
authors: Qingchen Tong, Yijie Zheng, Chuanfa Wu, Zhaoqi Wu
year: 2026
title: 'Freezing unified (α, β)-relative entropy of imaginarity with real quantum channels'
doi: 10.48550/arXiv.2612.16373
url: https://arxiv.org/abs/2612.16373v1
claim: The paper gives freezing criteria for unified conjugate divergence under real channels for qubit states and certain higher-dimensional X-states.
strata_touched: []
license: citation-only
triage: anchor
---

# Finite calibration by maximally imaginary pure states

For \(\alpha\in(0,1)\) and \(\beta\in(0,1]\), the unified conjugate divergence reaches its maximum precisely when \(\rho\) and \(\bar\rho\) have orthogonal supports. Indeed, its value decreases strictly with \(\operatorname{Tr}(\rho^\alpha\bar\rho^{1-\alpha})\), and that nonnegative trace vanishes exactly for orthogonal supports. A pure maximizer has the form \(\psi=(u+iv)/\sqrt 2\) for real orthonormal \(u,v\). The source studies freezing for individual qubit inputs and higher-dimensional X-state families. The finite calibration problem asks for the least number of pure maximizers whose freezing forces freezing on every pure maximizer. [Primary source](https://arxiv.org/html/2612.16373v1) · [Formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1986)

## Kraus characterization

For a minimal real Kraus family \(K_i\) of a channel from dimension \(d\ge2\) to dimension \(e\), the two output supports are the spans of \(K_i\psi\) and \(K_j\bar\psi\). Orthogonality is equivalent to \(\psi^T K_i^TK_j\psi=0\) for every \(i,j\). For a real symmetric matrix \(S\), the tests \((e_a+i e_b)/\sqrt 2\) for \(a<b\) make \(\psi^T S\psi=0\) exactly when all diagonal entries of \(S\) coincide and its off-diagonal entries vanish. Hence the complete freezing property is equivalent to
\[
\frac{K_i^T K_j+K_j^T K_i}{2}=G_{ij}I_d,\qquad G_{ij}=\frac{\operatorname{Tr}(K_i^TK_j)}d.
\]
The real Choi matrix supplies the minimal real Kraus family, so \(G\) is positive definite. Trace preservation gives \(\operatorname{Tr}G=1\). An orthogonal Kraus change diagonalizes \(G\), giving \(K_i=\sqrt{p_i}V_i\), with \(V_i^T V_j+V_j^T V_i=2\delta_{ij}I_d\). Equivalently, \((z,w)\mapsto\sum_i z_iV_iw\) is an orthogonal multiplication of type \([r,d,e]\) for Kraus rank \(r\). Conversely every such multiplication and positive probability vector determine a channel with the property. The Kraus operators are Hilbert–Schmidt orthogonal, so the rank is \(r\).

For square output, normalize \(V_1\) to the identity by an output rotation. The other \(V_i\) are pairwise anticommuting skew-orthogonal matrices. The Hurwitz–Radon theorem gives the largest Kraus rank \(8a+2^b\) when \(d=2^{4a+b}c\), \(c\) odd and \(0\le b<4\). For odd \(d\) every preserving channel is an orthogonal conjugation. In even dimension a real orthogonal complex structure \(J\) gives the irreversible example \(\rho\mapsto(\rho+J\rho J^T)/2\). For rectangular output the rank question has the classical sums-of-squares formulation. Hurwitz–Radon matrices also occur in the related problem of masking real states. [Hurwitz](https://doi.org/10.1007/BF01448439) · [Zhu, §§IV–V](https://arxiv.org/abs/2010.07843v2)

## Sharp calibration with the two orthogonal output flags

Let \(D=d(d+1)/2-1\) be the dimension of the traceless real symmetric input matrices. A probe \((u+iv)/\sqrt2\) tests the two directions \(uu^T-vv^T\) and \(uv^T+vu^T\). We show that \(\lceil D/2\rceil\) pairs can span the space. Let \(W\) be the span already obtained. If its codimension is at least two and no pair adds two independent directions, take independent \(A,B\in W^\perp\). For every orthonormal \(u,v\) this gives
\[
(u^TAu-v^TAv)u^TBv=(u^TBu-v^TBv)u^TAv.
\]
Taking \(u,v\) from an eigenbasis of \(A\) shows that \(B\) is block diagonal in the eigenspaces of \(A\). Diagonalize \(B\) within them. In the common eigenbasis take \(u=(e_i+e_j)/\sqrt2\) and \(v=(e_i-e_j+\sqrt2 e_k)/2\) for distinct indices. The displayed relation gives collinearity of the three ordered eigenvalue pairs \((a_i,b_i),(a_j,b_j),(a_k,b_k)\). Since the \(a_i\) are not all equal, \(B\) is a linear combination of \(A\) and \(I\). Trace zero makes \(B\) proportional to \(A\), a contradiction. For \(d=2\) simultaneous diagonalization alone gives this contradiction. At codimension one, use two eigenvectors of a nonzero element of \(W^\perp\) with different eigenvalues. This proves the upper bound.

For the lower bound, fewer probes leave a nonzero traceless symmetric (A) orthogonal to every tested direction. With extremal eigenvalues (a<b), use (E_+=(A-aI)/(b-a)) and (E_-=I-E_+). Put (K_pm=V_pmsqrt{E_pm}), where (V_pm) embed the supports into orthogonal output subspaces. Both effects have rank at most (d-1), so these subspaces fit whenever (ege 2d-2). The symmetric cross-product vanishes, and each diagonal Kraus product lies in the span of (I,A). The channel freezes every tested probe. A maximizer built from eigenvectors of (A) at (a,b) yields a real output, because the two flags retain those eigenvectors separately. Thus the exact count is (lceil D/2
ceil) for every (ege 2d-2).

## Two probes for square qutrit channels

For \(d=e=3\), take \(v_\pm=(e_1\pm e_3)/\sqrt2\) and probe \((e_2+i v_\pm)/\sqrt2\). If both freeze, write \(K(z)=\sum_i z_i K_i\) for real \(z\). In the basis \((v_+,e_2,v_-)\), the diagonal entries of \(K(z)^TK(z)\) coincide and the entries coupling \(e_2\) to \(v_+\) and \(v_-\) vanish. In the original basis this says
\[
K(z)^TK(z)=g(z)I+h(z)\operatorname{diag}(1,0,-1).
\]
The quadratic form \(g(z)=\|K(z)\|_{\mathrm{HS}}^2/3\) is positive definite by minimality. The determinants give \(\det(K(z))^2=g(g+h)(g-h)\). If \(h\) is not a multiple of \(g\), normalize \(g\) to the Euclidean form, diagonalize \(h\), and restrict to the plane of two distinct eigenvalues of \(h\). There \(g=x^2+y^2\) is irreducible over the reals and divides neither \(g+h\) nor \(g-h\). The product has an irreducible factor of odd multiplicity, contradicting the square identity. Thus \(h\) is a multiple of \(g\). Trace preservation, applied by summing \(K_i^TK_i\), makes that multiple zero.

Polarization gives the complete Kraus condition. In odd dimension a skew-orthogonal relative matrix is impossible, so the qutrit channel is a real orthogonal conjugation. A single probe cannot certify it. Pinching onto its real two-plane and the orthogonal line fixes that probe and loses the maximum on a probe spanning the two subspaces.

## Cross-block coherences in the source's freezing tests

Theorems 2 and 3 assert full-channel orthogonal conjugation from freezing on block-pure X-states. Pinching onto the reverse-index coordinate blocks fixes every X-state, including every tested state, and discards off-block coherences when there are at least two blocks. The complete class of real channels preserving the X-state algebra and freezing the source's family is
\[
\Phi(X)=U\left(\sum_{s,t}G_{st}P_sXP_t\right)U^T,
\]
where \(U\) permutes the pair blocks by real orthogonal maps and fixes the central line as a block when present. The matrix \(G\) is a real positive semidefinite correlation matrix with unit diagonal. The same result holds for arbitrary fixed strictly positive block weights with independently variable pure nonreal pair inputs. A rank-one \(G\) gives a real orthogonal channel. Every higher rank permits loss of cross-block coherence. [Source, Theorems 2 and 3](https://arxiv.org/html/2612.16373v1) · [Complete classification proof](https://github.com/the-omega-institute/trureturing-requests/issues/1986#issuecomment-7627769444)

For the proof, first choose independent circular pure states in the pair blocks. Joint concavity of the trace affinity \(Q(\rho)=\operatorname{Tr}(\rho^\alpha\bar{\rho}^{1-\alpha})\) forces each pair branch to have zero affinity. The real central branch, when present, contributes its original weight to the lower bound. If two input pairs shared a destination, independent choices of conjugate signs would fill both circular lines and increase affinity above that bound. Counting the pair blocks gives a permutation. Strict increase of fractional-power trace affinity when a circular projector is added to a nonzero real central contribution excludes leakage from the center into any pair. Within each routed pair, freezing of the total implies freezing of the pair affinity by data processing and strictly positive weights. The source's qubit Bloch formula then forces a real orthogonal pair channel. Each real Kraus restriction is proportional to that pair's orthogonal matrix, giving the stated Gram correlation on off-block entries.
