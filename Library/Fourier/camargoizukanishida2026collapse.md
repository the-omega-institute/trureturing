---
bibkey: camargoizukanishida2026collapse
authors: Hugo A. Camargo, Norihiro Iizuka, Mitsuhiro Nishida
year: 2026
title: 'Collapse of Genuine Multi-Entropy in Gaussian States'
doi: 10.48550/arXiv.2612.15680
url: https://arxiv.org/abs/2612.15680v1
claim: 'The source proves phase-sector collapse for pure bosonic Gaussian states and asks which arguments extend to qudit stabilizers. The proof below gives an all-replica rank formula in odd characteristic and proves phase merging when the replica index is coprime to the characteristic.'
strata_touched: []
license: citation-only
triage: anchor
---

# Replica rank and phase merging for odd-characteristic stabilizer states

Let \(p\) be an odd prime. For every normalized pure \(p\)-dimensional Pauli stabilizer state with \(q\ge2\) parties, the anchored replica contraction at every integer \(n\ge2\) is positive and is a power of \(p^{-1}\). The exact exponent comes from a family of replica translation operators over \(\mathbb F_p\). In the coprime regime \(p\nmid n\), this gives a scalar phase-rank sum and reduces every arity \(q>n\) to at most \(n\) parties. In particular the normalized ternary four-party identity \(\mathrm{GM}^{(4)}_3(a)=(1/9-a)I_3\) holds for odd prime \(p\ne3\). [Source, §9–10](https://arxiv.org/html/2612.15680v1) · [Formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1991)

## The sign of the replica sum

The local Clifford graph normal form writes the amplitudes as \(p^{-m/2}\chi(x^\mathsf{T}Ax/2)\), with \(A\) symmetric and zero diagonal over \(\mathbb F_p\), \(m\) the number of sites, and \(\chi\) a nontrivial additive character. Local unitaries within a party commute with the corresponding replica permutation on tensor powers, so the contraction is unchanged by this normal form. [Bahramgiri–Beigi, Lemma 7](https://arxiv.org/pdf/quant-ph/0610267)

Let \(H=(\mathbb Z/n)^{q-1}\), and let \(s_u\in H\) be the anchored replica shift of the party containing site \(u\). Write \(T_s\) for translation by \(s\). Substituting graph amplitudes gives the normalized character sum of \(x^\mathsf{T}Bx/2\) on \(\mathbb F_p^{m|H|}\), where
\[
 B_{uv}=A_{uv}(T_{s_u-s_v}-I).
\]
The symmetry follows from \(T_s^\mathsf{T}=T_{-s}\). The opposite convention for the replica shift replaces the operators by their conjugates under simultaneous inversion.

Let \(J\) invert the replica labels and use the block involution \(R_u=T_{s_u}J\). It is orthogonal, and \(R_u T_{s_u-s_v}R_v=I\) while \(R_uIR_v=T_{s_u-s_v}\). Consequently \(R^\mathsf{T}BR=-B\). Since \(2\) is invertible, \(R\) splits the space into its two eigenspaces. The bilinear form \(B\) is zero within either eigenspace. Its matrix in this direct sum has off-diagonal blocks \(C,C^\mathsf{T}\). Character orthogonality on the second summand gives
\[
 Z_n^{(q)}=p^{-\operatorname{rank} C}
          =p^{-\operatorname{rank} B/2},\qquad
 S_n^{(q)}=\frac{\log p}{2(n-1)n^{q-2}}\operatorname{rank}B.
\]
This proof applies when \(p\mid n\). It also covers the field-and-trace Pauli convention in odd prime-power local dimensions. Write each local field in a prime-field basis and use the trace-dual basis for the phase labels, giving prime-dimensional Pauli coordinates inside the same party.

## Scalar phase sectors and their scope

If \(p\nmid n\), diagonalize the replica translations over a splitting field for the \(n\)-th roots of unity. Rank is unchanged by field extension. Each sector is indexed by anchored phase labels \(t\) with \(t_q=1\), and the block has entries \(A_{uv}(t_u/t_v-1)\). Here \(t_u\) denotes the phase of the party of \(u\). Multiplying column \(v\) by \(t_v\) gives the alternating matrix \(A_{uv}(t_u-t_v)\).

For a partition \(\rho\) of the parties, the rank sum of the merged state is exactly the sum over original labelings constant on each block of \(\rho\). On the partition lattice, the Möbius sum from the discrete partition selects injective phase labelings, which are absent when \(q>n\). With the replica normalization this yields
\[
 \sum_\rho\mu(\hat 0,\rho)n^{|\rho|-2}S_n^{(|\rho|)}(\rho)=0
\]
with the one-party term zero. Iterating the relation lowers the arity to at most \(n\). At \(n=3,q=4\) the coefficients are \(9,-3,2,1\) on the full entropy, sum of pair mergers, sum of singleton cuts and sum of balanced cuts, respectively. Inserting this relation into the genuine subtraction gives \((1/9-a)I_3\). Akella and Gadde prove the qubit odd-replica rank sum under a convention omitting the arity factor \(n^{-(q-2)}\). [Akella–Gadde, §II and Appendix A](https://arxiv.org/html/2610.27080v1)

For \(n=p^a n_0\) with \(p\nmid n_0\), use the Chinese remainder decomposition of \(H\). Each scalar phase sector of the \(n_0\)-factor retains the translations \(P_s\) on \((\mathbb Z/p^a)^{q-1}\). Replace the scalar entry \(t_u/t_v-1\) by the operator \((t_u/t_v)P_{s_u-s_v}-I\), and sum these block ranks. Equal prime-to-\(p\) phase labels can carry distinct remaining translations. In characteristic three the source's weighted four-qutrit link state has full rank \(80\) at replica index three and \(\mathrm{GM}^{(4)}_3(0)=-4\log(3)/9\). The proof and rank certificate in the formalization request recover the source's failure of bipartition-only collapse. [Source, Eq. (71)](https://arxiv.org/html/2612.15680v1)

## The binary replica-two factorization

Let \(q\ge 2\). For any normalized pure qubit stabilizer state with arbitrary party sizes, the anchored replica-two contraction satisfies
\[
Z_2^{(q)}=\prod_{\{S,S^c\}}\operatorname{Tr}\rho_S^2,
\qquad
S_2^{(q)}=2^{2-q}\sum_{\{S,S^c\}}S_2(\rho_S).
\]
Each unordered nontrivial cut occurs once. Akella, Gadde and Pandey establish the two- and three-party cases and conjecture a wider Coxeter formula in the squared-invariant convention. Camargo, Iizuka and Nishida prove this unsquared formula for Gaussian states and record the arbitrary-party stabilizer case as open. The proof here uses the binary replica group algebra. [Akella–Gadde–Pandey, §V.3](https://arxiv.org/html/2601.16258v1#S5.SS3) · [Camargo–Iizuka–Nishida, Eq. (26) and §9](https://arxiv.org/html/2612.15680v1#S9) · [Formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1995)

Use graph normal form with a binary symmetric zero-diagonal adjacency \(A\) on \(m\) qubits, and write \(c(u)\) for the party of qubit \(u\). Each party's repeated unitary commutes with that party's replica permutation. Both the contraction and the cut purities are therefore invariant under the local Cliffords giving the graph normal form. With \(I=\{1,\dots,q-1\}\), let \(G=\mathbb F_2^I\), \(s_i\) be the coordinate vectors and \(s_0=0\) for the anchor. If \(\psi\) denotes the graph amplitude, the invariant expands as
\[
 \sum_x\prod_{r\in G}
 \overline{\psi((x_{u,r})_u)}\,\psi((x_{u,r+s_{c(u)}})_u).
\]
The graph amplitudes contribute \(2^{-m|G|}\). On a graph edge \(uv\), relabeling the shifted replica index by \(s_{c(u)}\) gives the relative shift \(s_{c(u)}+s_{c(v)}\).

Set \(R=\mathbb F_2[G]\), let \(g_i\) denote the group element for \(s_i\), set \(e_i=1+g_i\), and put \(e_0=0\). Write \(\lambda:R\to\mathbb F_2\) for the identity coefficient. The \(e_i\) generate \(R\) with \(e_i^2=0\), and \(\lambda(ab)\) is the dot product in the group basis. Associate the replica bits \(a_u\in R\) of qubit \(u\) with \((a_u,e_{c(u)}a_u)\) in \(W_{c(u)}=\{(a,e_{c(u)}a):a\in R\}\). The graph phase is the sum over edges, weighted by \(A_{uv}\), of the pairings
\[
 B((a,z),(b,w))=\lambda(aw+zb+zw).
\]
Indeed, the unshifted and shifted phases on edge \(uv\) carry the coefficient \(1+g_{c(u)}g_{c(v)}=e_{c(u)}+e_{c(v)}+e_{c(u)}e_{c(v)}\).

For \(T\subseteq I\) put \(e_T=\prod_{j\in T} e_j\) and \(U_T=(e_T\prod_{j\notin T}g_j,0)\). The \(U_T\) form a triangular basis of \(W_0\), and \(U_T\) belongs to \(W_i\) for \(i\in T\). For nonempty \(S\subseteq I\) put
\[
 V_S=\left(\sum_{i\in S}e_{S\setminus\{i\}},\,e_S\right).
\]
Then \(V_S\in W_i\) for every \(i\in S\) and \(B(U_T,V_S)=\mathbf 1_{T=I\setminus S}\). For the pairing, a repeated generator kills the product, while the factors \(g_j\) on any remaining coordinates prevent an identity contribution. All \(U\)-\(U\) pairings vanish. A \(V_S\)-\(V_L\) pairing with \(S\cap L\ne\varnothing\) is also zero. If the intersection has at least two elements, every term has a repeated generator. If the intersection has one element, the two terms from omitting that element agree and cancel.

Fix an order on the nonempty subsets and replace each \(V_S\) by
\[
 V'_S=V_S+\sum_{L>S}B(V_S,V_L)\,U_{I\setminus L}.
\]
A nonzero coefficient requires \(S\cap L=\varnothing\), so the correction preserves membership in every \(W_i\) with \(i\in S\). The \(U\)-\(V\) pairings stay fixed, and each off-diagonal \(V\)-\(V\) pairing cancels exactly once. For each nonempty \(S\), the self-pairing is \(\lambda(e_S^2)=0\), since the correction leaves the second coordinate equal to \(e_S\). For each non-anchor \(i\), the vectors \(U_T\) with \(i\in T\) and \(V'_S\) with \(i\in S\) form a basis of \(W_i\). Independence follows from the distinct second coordinates \(e_S\) and the triangular \(U_T\) basis, and the count is \(|G|\).

Index the basis for party \(i\) by \(S\subseteq I\), taking \(V'_S\) when \(i\in S\) and \(U_{I\setminus S}\) otherwise. The empty sector has zero phase. Each nonempty sector gives exactly the bilinear phase across its cut, with matrix \(M_S=A[V(S),V(S^c)]\), where \(V(S)\) is the qubit set of the parties in \(S\). The normalized character average of the bilinear phase is \(2^{-\operatorname{rank}M_S}\) by orthogonality in the second argument. The same number is the graph cut purity. After removing within-side graph gates, the reduced density matrix has equal entries on each coset of \(\ker M_S^\mathsf T\) and zero entries between cosets, so its nonzero spectrum is flat with rank \(2^{\operatorname{rank}M_S}\). The independent cut factors yield the displayed theorem. The finite-Coxeter formula extends this conclusion with descent-set multiplicities. [Finite-Coxeter proof](akellagaddeandpandey2026coxinvariants.md)
