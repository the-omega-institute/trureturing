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
