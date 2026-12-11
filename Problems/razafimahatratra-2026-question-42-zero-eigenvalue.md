---
slug: razafimahatratra-2026-question-42-zero-eigenvalue
bibkey: razafimahatratra2026nondiagonalizable
doi: 10.48550/arXiv.2612.10138
url: https://arxiv.org/abs/2612.10138v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/CayleyGraphs/RazafimahatratraQuestion42.result
---

# Razafimahatratra Question 4.2, zero eigenvalue

## Problem

Question 4.2 asks, conditional on the non-diagonalizability of \(\Gamma_q\),
whether zero is an eigenvalue, whether zero detects non-diagonalizability,
and whether \(\operatorname{rank}(B_q)-\operatorname{rank}(B_q^2)\ge q\).

Let \(F\) be a finite field of odd cardinality \(q\) and \(G=\operatorname{PSL}_2(F)\).
The Section 2 connection set \(C_q\) is the union of the families
\((x,x^{-1})\), \((x,x^2)\), and \((x^{-2},x^{-1})\), where \(x\)
runs through the conjugates of the transvection with upper-right entry \(1\).
An arc \(u\to v\) means \(vu^{-1}\in C_q\). The matrix entry \(A_{uv}\) is
the indicator of that arc. With \(\Phi(g)e_p=e_{gp}\), the literal
Section 3.1 operator is \(B_q=\sum_{(g,k)\in C_q}\Phi(g)\otimes\Phi(k)\).
Thus \(B_q\) sums inverse pullbacks and \(B_q^\mathsf{T}\) sums forward
pullbacks. Both sums count distinct connections once.
[Question 4.2](https://arxiv.org/html/2612.10138v1#S4.Thmthm2) · [Section 2](https://arxiv.org/html/2612.10138v1#S2) · [Section 3.1](https://arxiv.org/html/2612.10138v1#S3.SS1)

## Motivation

The frozen first-clause result supplies a nonzero kernel vector for either
odd residue class. The universal detection and rank bounds ask for a
\(q\)-dimensional family in the intersection of the image and kernel.
[#43332](https://github.com/the-omega-institute/trureturing/issues/43332) · [Literature note](../Library/CayleyGrowth/razafimahatratra2026nondiagonalizable.md)

## Gap

The finite computations in the source give a finite window for the rank
difference. The universal lower bound requires a uniform chain construction,
an intertwiner for the exact Section 2 adjacency, and the conditional
scope in the Hermitian residue class.

## Route

For \(q\equiv3\pmod4\), let \(n=q+1\). Contract the kernels
\(U(a,b,c)=n[a=b=c]-[a=b]-[b=c]-[c=a]+2/n\) and
\(T(a,b,c)=\chi(\det(v_a,v_b)\det(v_b,v_c)\det(v_c,v_a))\)
in their third coordinate against mean-zero functions. The two
contractions embed two copies of the same \(q\)-dimensional space. The
translation pairings give the forward block
\[
\frac{|C_q|}{q-1}\begin{pmatrix}1&\chi(2)\\-\chi(2)&-1\end{pmatrix}.
\]
The block is square-zero and maps the first copy injectively onto the
chain bottoms. Swapping coordinates intertwines \(B_q^\mathsf{T}\) with
\(B_q\) because \((g,k)\mapsto(k^{-1},g^{-1})\) permutes \(C_q\). The
componentwise orbit map intertwines \(B_q^\mathsf{T}\) with \(A\) by
injective pullback. Restricting each operator to its image gives the two
rank bounds. Its nonzero image-kernel intersection detects failure of
diagonalizability at zero.

For \(q\equiv1\pmod4\), a square root of \(-1\) conjugates the transvection
to its inverse. The connection set is inverse-closed and the real
adjacency matrix is Hermitian, so its complex eigenvectors form a
unitary basis. The non-diagonalizability premise of Question 4.2 fails
in this branch.

## Falsifier

A finite field with \(q\equiv3\pmod4\) where either source matrix has
fewer than \(q\) independent length-two zero chains would falsify the
universal lower bound. A non-Hermitian adjacency in the \(q\equiv1\pmod4\)
class would falsify the stated complementary branch.

## Evidence

The frozen result is the declaration RazafimahatratraQuestion42.result.
The PSL2Jordan modules bind the literal matrices as B_q and adjacencyMatrix.
The declarations projective_chain_family, B_q_chain_family and
cayley_chain_family give the injective bottom families with
chain_parameter_finrank measuring their dimension. B_q_rank_gap,
cayley_rank_gap and cayley_nondiagonalizable give the conclusions for
\(q\equiv3\pmod4\), including Conjecture 4.1. The declarations
adjacency_isHermitian and adjacency_diagonalizable give the
\(q\equiv1\pmod4\) branch.
[Analytic proof](https://github.com/the-omega-institute/trureturing/issues/43332#issuecomment-7625615942) · [Universal statement](https://github.com/the-omega-institute/trureturing/issues/43332#issuecomment-7625387965)

## Triage

The first clause follows from the frozen nonzero adjacency-kernel vector.
The remaining conditional clauses hold by the zero-chain construction
and the Hermitian branch. In characteristic three all three connection
families coincide as sets, and the block uses the actual union cardinality.
Equality in the lower bound is open.

## ASSUMED-UNVERIFIED

The bounded literature search leaves exhaustive priority unverified.
The argument takes the literal permutation sum in Section 3.1 and
does not use the displayed irreducible multiplicities there.
