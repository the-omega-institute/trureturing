---
slug: kumar-sharma-2026-total-centred-regular-equality
bibkey: kumarsharma2026localenergy
doi: 10.48550/arXiv.2610.24517
url: https://arxiv.org/abs/2610.24517v1
triage: theorem
motivation_gids:
  - D5/S3/Combinatorics/Graph/SubgroupGenerating/CyclicExtensionRefutation.averageDegree
---

# Kumar–Sharma's total centred-energy equality problem

## Problem

Kumar and Sharma ask about “equality among regular connected graphs in the total centred bound for that range” in §4, printed p. 14. The range is $0<\alpha<1$, and the bound is Theorem 15, equation (12). [Original paper](https://arxiv.org/pdf/2610.24517v1#page=14)

| Source clause | Lean counterpart |
| --- | --- |
| Finite, simple, connected, regular graph of order at least two | `SimpleGraph V` on a finite vertex type, `Connected`, `IsRegularOfDegree r`, and `2 ≤ Fintype.card V` |
| Interior range | Real `α` with `0 < α` and `α < 1` |
| Centred degree-adjacency mixture | `centredMatrix G α` uses $C_\alpha(G)=\alpha D(G)+(1-\alpha)A(G)-\alpha(2|E(G)|/|V(G)|)I$ |
| Nuclear norm | `centredEnergy G α` sums the absolute real eigenvalues of this symmetric matrix with multiplicity |
| Vertex-deletion sum | `totalCentredDeletionEnergy G α` uses the induced graph on vertices distinct from the deleted vertex, with its own average degree |
| Equality classification | `result` gives $\ell_\alpha^C(G)=2E_\alpha(G)$ iff $|V(G)|=2$ |

## Motivation

The deviation term in (12) is zero on a regular source graph. Theorem 19 establishes strictness for connected nonregular graphs in the interior range, leaving this regular case as the remaining connected equality question.

The frozen `CyclicExtensionRefutation.averageDegree` defines the mean degree used to centre the source and deletion matrices.

## Gap

The argument must account for zero eigenvalues of the source adjacency matrix and for both vanishing and nonvanishing of the coefficient in the projector entry equation. The hypotheses allow all finite connected regular graphs of order at least two.

## Route

Write $s=1-\alpha$ and $A=A(G)$. The zero-extended deletion matrices $B_v$ sum to $(n-2)sA$. Equality forces the sign of $A$, with sign zero at the zero eigenvalue, to maximize the nuclear-norm pairing on every $B_v$. The maximization condition forces commutation. The row sums show that this sign fixes every column of $A+aI$, where $a=sr+\alpha r/(n-1)>0$. Consequently the only possible nonpositive eigenvalue of $A$ is $-a$, and the negative spectral projector $P$ commutes with every $B_v$.

The equation $B_vPe_v=0$ yields
$$
(b-\alpha A_{uv})P_{uv}=s A_{uv}P_{vv},\quad b=\alpha r/(n-1)-sa.
$$
For $b\ne0$, the projector vanishes off the diagonal and the edges. Its row sums and $PA=-aP$ then force $a=1$. An induced three-vertex path would have a negative quadratic form for $A+I$. For $b=0$, the commutator entry along such a path instead forces $P(e_v-e_w)=0$ for the endpoints. The adjacency quadratic form of that vector is zero, contradicting strict positivity on the kernel of $P$.

Connectedness then gives completeness. The complete graph has eigenvalue $-1$, while $a=1+(n-2)s>1$ for $n\ge3$. At order two the two retained graphs are singletons, each with centred energy zero.

## Falsifier

A finite connected regular graph of order at least three attaining equality in the interior range would contradict the classification. The assertion uses the actual average degree of each deletion.

## Evidence

The kernel-checked `D5/S3/Combinatorics/SpectralGraph/KumarSharmaCentredEnergy.result` has
statement ID `sha256:d6dec326bd40e8eb2b1e0ad004ae3b22e567a3fdce037162523433c2e894f3dd`.
Its axiom closure is `Classical.choice`, `Quot.sound`, and `propext`.
The source-bound Reg registration is `declared_validated` in the report scoped to the
mathematical module, its Reg mirror, and their imports. Its observed quantity is the
source graph’s centred energy as a function of the real parameter. Varying this one
observation leaves the source hypotheses and the total deletion sum fixed.

The admission basis is external open-problem resolution. The proof derives
`Z * (A + a • 1) = A + a • 1` from all deletion commutators and their row sums.
This intermediate identity supplies the spectral conclusion used in both cases.
The direct frozen dependency `CyclicExtensionRefutation.averageDegree` has declaration
statement ID `sha256:9fbbbe8438abb272efbe2dc83c765fa8f00edfabbb5074403bdf58a01d9b6b77`.
Publication of the resolution is pending canonical freeze.

## Triage

### What the Lean theorem establishes

The common trace maximizer is the source adjacency sign. Its action on the deletion row sums supplies the nonsingularity conclusion and the single possible negative eigenvalue. The projector equations then determine which connected regular graphs can attain the bound. The order-two case is $K_2$, and it attains the bound throughout the interior range.

Together with Theorem 19 of the paper, the regular-case result gives the connected equality classification for (12) at order at least two. Theorem 19 supplies the nonregular case in the paper. The questions about disconnected graphs, endpoint parameters, and the optimal fixed-order coefficient are outside this result.

## ASSUMED-UNVERIFIED

Literature completeness and priority beyond the recorded search remain unverified. [#36166](https://github.com/the-omega-institute/trureturing/issues/36166)
