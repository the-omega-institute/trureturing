---
bibkey: yanggour2026localrenyi
authors: Sirui Yang; Gilad Gour
year: 2026
title: The One Half Threshold for Local Additivity of Rényi Output Entropy
doi: null
url: https://arxiv.org/abs/2612.06433v1
claim: "Theorems 11 and 15 prove invertible local additivity and tensorization of quadratic growth at arbitrary rank. Section VI asks whether singular local minima without quadratic growth tensorize for 1/2<α<1."
strata_touched:
  - D5/S3/Quantum/Schatten/UnitarilyInvariantNorm
license: citation-only
triage: anchor
---

# Singular local Rényi additivity in crossing subspaces

## Verified locator and attribution

Source: https://arxiv.org/abs/2612.06433v1

[TeX source](https://arxiv.org/src/2612.06433v1), `main.tex`:
Theorem 11 (`thm:positive`) treats normalized invertible local minima for
`1/2≤α<1`, including degenerate minima. Theorem 15 (`ext:thm:singular`)
and Corollary 16 tensorize local quadratic growth at arbitrary rank for
`1/2<α<1`, including rectangular matrices and any finite number of factors.
Section VI (Discussion), page 21 of the [PDF](https://arxiv.org/pdf/2612.06433v1),
asks whether singular local minima without quadratic growth tensorize.

The crossing-subspace theorem establishes a partial result on the source
question. The general question for singular local minima remains open.
[Complete proof and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1782)

## Quantitative crossing-subspace theorem

Fix `1<p=2α<2` and finitely many rectangular complex matrices
`X_i=diag(D_i,0)` in singular-vector coordinates, with `D_i>0` diagonal and
`‖X_i‖HS=1`. Let `K_i=ℂX_i⊕W_i` be complex-linear, where every
`H∈W_i` has crossing blocks `H=[0 B_i(H); C_i(H) 0]` in the support/null
splitting. Put `q_i=Tr(D_i^p)` and define the Hermitian quadratic form

```text
Q_i(H) = (p/2) Σ_j (d_ij^(p−2) − q_i)
                    (‖B_i(H)_(j,:)‖HS² + ‖C_i(H)_(:,j)‖HS²).
```

Assume `Q_i≥0` and
`C_i(H)D_i⁻¹B_i(H)≠0` for every nonzero `H∈ker Q_i`.
There is no injectivity assumption on either crossing-block map outside
`ker Q_i`. Then `X=⊗_i X_i` is a strict local minimum modulo phase of
`f_p(Y)=Σ_j σ_j(Y)^p` on the Hilbert–Schmidt unit sphere of `K=⊗_i K_i`.

For the quantitative statement write the projective chart as
`Y=(X+Z)/√(1+‖Z‖HS²)`, with `Z∈K∩X⊥`. The orthogonal tensor-sector
decomposition is `Z=x+w`: singleton sectors are
`x=Σ_i X_1⊗⋯⊗H_i⊗⋯⊗X_n`, and `w=Σ_|S|≥2 w_S` contains the mixed
sectors. Identify each `w_S` with its coefficient in `⊗_{i∈S}W_i`, with
the fixed `X_j` in the other factors. Let `Δ(w)` be its null–null
compression for the product support. Define the Hermitian operators `R_i`
on `W_i` by `⟨H,R_i H⟩=q_i‖H‖HS²+(2/p)Q_i(H)` and put

```text
q(x) = Σ_i (∏_{j≠i} q_j) Q_i(H_i),
P(w) = (p/2) Σ_|S|≥2 (∏_{j∉S} q_j)
       ⟨w_S, [(⊗_{i∈S} R_i) − (∏_{i∈S} q_i)I] w_S⟩,
G(Z) = q(x) + P(w) + ‖x‖HS^(2p) + ‖Δ(w)‖HS^p.
```

There are constants `c,C,ε>0`, depending on the fixed exponent, factor spaces
and matrices, such that

```text
c G(Z) ≤ f_p((X+Z)/√(1+‖Z‖HS²)) − f_p(X) ≤ C G(Z)
                                                    (‖Z‖HS<ε).
```

Thus a nonzero singleton direction in `ker Q_i` has growth exactly
`|t|^(2p)=|t|^(4α)` and prevents quadratic growth in that factor. The mixed
rank-creation scale is `‖Δ(w)‖^p=‖Δ(w)‖^(2α)`, alongside the nonnegative
quadratic terms `q(x)` and `P(w)`. Zero tangent spaces or mixed sectors
contribute no terms. Constants are local to the fixed finite-dimensional
data; no dimension-uniform or endpoint estimate is asserted.

## Nonflat example

Choose any nonflat positive diagonal `D=diag(d_1,…,d_r)`, `r≥2`, with
`Σ_j d_j²=1`, and any null dimension `m≥1`. Set `e=(d_1,…,d_r)ᵀ` and

```text
X = diag(D,0_m),   W = {H(h): h∈ℂ^m},
H(h) = [0 e hᵀ; h eᵀ 0].
```

Here transpose is the ordinary transpose, so `W` is complex-linear.
Since `Σ_j d_j² d_j^(p−2)=q=Tr(D^p)`, the form `Q` vanishes identically,
whereas `C(h)D⁻¹B(h)=(Σ_j d_j)hhᵀ≠0` for `h≠0`. For example,
`D=diag(√3/2,1/2)` has distinct positive singular values. This gives
arbitrary tangent dimension `m`. The same space works at every order
`α∈(1/2,1)`.
Any finite product of these examples satisfies the theorem. Since every
`Q_i=0`, also `q=P=0`, and `Δ` is injective on the mixed sectors; the
two-sided growth simplifies to `‖x‖^(4α)+‖w‖^(2α)`. Flat `D` also works.

## Proof outline

1. **Regular cluster.** For `H=[0 B; C 0]`, block-diagonalize the squared
   singular matrix near `diag(D²,0)`. A contour enclosing its positive
   spectrum defines a real analytic positive-cluster trace, including at
   repeated positive singular values. Its quadratic coefficient, after
   sphere normalization, is exactly `Q(H)`. In the product, label a block
   by its row and column null sets `A,B`. A sector `S` occurs only when
   `A∩B=∅` and `A∪B=S`. The regular quadratic term is `q(x)+P(w)−E(w)`,
   where `0≤E(w)≤C‖Δ(w)‖²`; the omitted crossing patterns lie in the
   null–null compression. Independent null-space sign changes remove
   cross-sector quadratic terms and all singleton-only cubic terms.
   The remaining analytic error is bounded by a constant times
   `‖x‖²‖w‖+(‖x‖+‖w‖)‖w‖²+(‖x‖+‖w‖)^4`.

2. **Mixed-sector coercivity.** Since `R_i≥q_i I`, one has `P≥0` and
   `ker P|_S=⊗_{i∈S}ker Q_i`. The Schur hypothesis implies that each of
   `B_i,C_i` is injective on `ker Q_i`: a zero block would make their
   product zero. On each mixed kernel sector choose a nonempty proper
   null-row subset; its `Δ` block is a tensor of these injective restricted
   maps. Different sectors occupy different blocks. Hence `Δ` is injective
   on `ker P`, and compactness gives `‖w‖²≤C(P(w)+‖Δ(w)‖²)`.

3. **Singleton Schur control.** Write `D=⊗_i D_i` and let
   `S_Z=Δ(w)−Z_null,support D⁻¹ Z_support,null`.
   Its diagonal block with singleton null label `i` is exactly
   `−C_i(H_i)D_i⁻¹B_i(H_i)⊗_{j≠i}D_j`; mixed sectors cannot contribute
   to that block. The positive minimum of
   `Q_i(H)+‖C_i(H)D_i⁻¹B_i(H)‖` on the unit sphere yields
   `‖x‖²≤C(‖S_Z‖+q(x))`. Together with the mixed bound and
   `‖S_Z−Δ(w)‖≤C(‖x‖²+‖w‖²)`, this gives, after shrinking the chart,
   `‖x‖²+‖Δ(w)‖≤C(‖S_Z‖+q(x)+P(w))` and the reverse control
   `‖S_Z‖≤C(‖Δ(w)‖+‖x‖²+P(w))`.

4. **Small cluster and absorption.** Uniformly bounded invertible
   triangular multipliers reduce `X+Z` to `diag(D,S_Z)`. Singular-value
   min–max compares the small cluster, including rectangular zero padding,
   with `S_Z`; its normalized p-power sum is comparable to `‖S_Z‖^p`.
   The preceding controls make `q(x)+P(w)+‖S_Z‖^p` comparable to `G(Z)`.
   Since `1<p<2`, `‖Δ(w)‖²=o(G)`, `‖x‖⁴=o(G)` and `‖w‖²=O(G)`;
   hence `‖x‖²‖w‖=o(G)` and every remaining analytic error is `o(G)`.
   This proves the two-sided estimate and strictness.

## Channel interpretation and remaining scope

The Stinespring coefficient-matrix dictionary sends a Hilbert–Schmidt unit
matrix `Y` to output `YY*`. Its Rényi entropy is
`H_α(YY*)=log(f_p(Y))/(1−α)`. This increasing smooth change of objective
near `f_p(X)>0` preserves the local minimum and the stated growth scales;
`f_p(X)=∏_i q_i` also gives additivity at the product point. The crossing
assumption and the Schur condition on `ker Q_i` delimit this paper result.
The full proof is available with the Lean formalization target.

## A one-factor quadratic-growth criterion

For two normalized local minima, let the mixed tangent space be
`(K_1∩X_1^⊥)⊗(K_2∩X_2^⊥)`. Suppose the regular quadratic form of
the product is positive definite on mixed directions with zero
null–null compression. Then the product remains a local minimum for
`2/3≤α<1`. The product is strict modulo phase if both factors are
strict. The curvature condition follows from Yang–Gour's coefficient
comparison when either factor has quadratic growth. Thus one such
factor suffices with an arbitrary local minimum in the other factor,
including singular minima with flatter growth.
[Proof and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1782#issuecomment-7496912824)

The positive singular cluster is smooth. The small cluster gives
strong convexity transverse to the null-compression kernel, with a
modulus that grows as its operator norm tends to zero. In moving
Schmidt coordinates this gives a uniform quadratic bound in mixed
directions. Hölder descent bounds the projective gradient of each
factor by its objective increment to the power `(p−1)/p`. The mixed
first derivative factors as the tensor product of these gradients.
For `p>4/3` the squared product is higher order than the sum of the
factor increments. At `p=4/3`, the gradient projected onto directions
with zero null compression has a vanishing Hölder coefficient near
the minimizing point. The diverging transverse modulus absorbs the
remaining part of the mixed derivative.
