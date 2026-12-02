---
slug: rajchel-korzekwa-puchala-zyczkowski-2021-doubly-circulant-monoid
bibkey: rajchelkorzekwapuchalazyczkowski2021birkhoff
doi: 10.1063/5.0046581
triage: theorem
motivation_gids:
  - D5/S3/Quantum/Matrix/Unistochastic/DoublyCirculantMonoid.result
---

# Failure of doubly circulant unistochastic closure

## Problem

G. Rajchel-Mieldzioć, K. Korzekwa, Z. Puchała and K. Życzkowski, *Algebraic and geometric structures inside the Birkhoff polytope*, [arXiv:2101.11288v1, §IV.2, p. 13, after Eq. (82)](https://arxiv.org/html/2101.11288v1#S4.SS2.p10.2), write

> Thus, this observation is consistent with a conjecture that doubly circulant unistochastic matrices form a monoid.

Definition 6 requires a complex circulant unitary realization. For every positive dimension, the formal claim asserts that the identity and the ordinary product of any two admitted real matrices are admitted. Associativity comes from ordinary matrix multiplication. The candidate is preregistered as Tier 1 in [issue #35362](https://github.com/the-omega-institute/trureturing/issues/35362).

## Motivation

A circulant matrix is diagonalized by the Fourier matrix. Lemma 21 shows that the scalar region bounded by the $d$-hypocycloid is closed under products. The eigenvalues of the matrix product are the coordinatewise products in the common Fourier order, so each stays in that region. The conjecture asks whether the resulting matrix has a circulant unitary lift.

## Gap

The literature screen in the preregistration covered the paper, the thesis arXiv:2204.13008, five distinct citing works, arXiv topic results, and the formal repository. It found no earlier settlement in that scope. The companion conjectures on bracelet closure and on lifting arbitrary circulant unistochastic matrices concern different sets or operations.

## Route

For dimension $2m$ with $m\ge5$, let $S e_j=e_{j+1}$ on cyclic indices and put $Q=S^m$. The projections $P_\pm=(I\pm Q)/2$ are self-adjoint, complementary, orthogonal, and commute with $S$. Thus $U=P_++SP_-$ is circulant unitary. Its entrywise squared norms give $B=(I+Q)(I+S)/4$. Ordinary multiplication gives $B^2=(I+Q)(I+2S+S^2)/8$.

## Falsifier

The first column of $B^2$ has six nonzero entries. Offsets $0,1,2$ and $m,m+1,m+2$ carry the weights $1/8,1/4,1/8$ in each block. A circulant unitary lift must have coefficients supported at those six offsets. Write its coefficients as two triples $(a_0,a_1,a_2)$ and $(b_0,b_1,b_2)$. Row orthogonality at lags $1,m+1,2,m+2$, added or subtracted in pairs, gives
$$
c_1\overline{c_0}+c_2\overline{c_1}=0,\qquad c_2\overline{c_0}=0
$$
for each triple $c=a+b$ and $c=a-b$. Each triple has at most one nonzero entry. Their supports therefore miss a common residue among $0,1,2$, where every putative lift has positive squared modulus. Dimension ten suffices to refute the universal claim.

## Evidence

The settling declaration is `D5/S3/Quantum/Matrix/Unistochastic/DoublyCirculantMonoid.result` in [the Lean module](../D5/S3/Quantum/Matrix/Unistochastic/DoublyCirculantMonoid.lean). It has the literal type `Not claim`. The private family proof constructs an admitted factor with a nonadmitted square at $2(n+5)$ for every natural $n$ and supplies the dimension-ten witness to the result.

## Triage

### What the settlement shows

- **Proved** by the family consumed by `D5/S3/Quantum/Matrix/Unistochastic/DoublyCirculantMonoid.result`. The two sector autocorrelations force at most two occupied residues modulo $m$ in the six-offset pattern, whereas the square occupies three. Every even dimension at least ten admits this counterexample.
- **Open in this dossier.** This family covers the stated even dimensions. The remaining dimensions and the least counterexample dimension are outside its scope. The spectral support argument in §IV.2 retains its stated scope.

## ASSUMED-UNVERIFIED

The wording was checked against arXiv v1. The version of record and worldwide priority remain unverified.
