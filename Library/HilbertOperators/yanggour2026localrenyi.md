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

The crossing-subspace theorem and the additional sufficient cases below are separate
results in the [formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1782). The general case where neither factor
has quadratic growth remains open beyond these sufficient cases.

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
assumption and the Schur condition on `ker Q_i` delimit the crossing-subspace
result. The full proof is available with the Lean formalization target.

## A pure-output factor preserves local minimality at every order

Paper theorem (independently reviewed). Let K_i be finite-dimensional
complex-linear rectangular matrix spaces, with Hilbert–Schmidt unit X_i∈K_i and
rank X_1=1. For each fixed order 0<α<∞, if X_2 is a local minimum of H_α(XX*) on
the unit sphere of K_2, then X_1⊗X_2 is a local minimum at the same order on the
unit sphere of K_1⊗K_2. At α=1 use von Neumann entropy. The same statement holds
for min-entropy H_∞(ρ)=−log λ_max(ρ). Neither factor needs quadratic growth.
[Independently reviewed proof and formalization
target](https://github.com/the-omega-institute/trureturing-requests/issues/1782#issuecomment-7499558908)

If X_2 is strict modulo phase, there is a neighborhood N of X_1⊗X_2 in the
unit sphere of K_1⊗K_2 whose exact equality locus is {Ψ∈N :
H_α(ΨΨ*)=H_α(X_2X_2*)}={Y⊗X_2∈N : Y∈K_1, ‖Y‖HS=1, rank Y=1}. This includes α=1
and α=∞. Consequently, with a strict partner X_2, the product is strict modulo
phase if and only if X_1 is isolated modulo phase among the nearby rank-one unit
matrices in K_1.

Represent matrices as vectors in output and environment registers A_i⊗E_i and
write X_1=a_0⊗e_0 with both vectors unit. Fourier transforms of orthonormal
bases containing a_0 and e_0 give bases (a_k) and (e_j) with squared overlaps
1/d_A and 1/d_E, where d_A=dim A_1 and d_E=dim E_1; this includes dimension one.
For unit Ψ near X_1⊗X_2, set Ψ_j=(⟨e_j|⊗I)Ψ∈A_1⊗K_2 and Ψ_jk=(⟨a_k|⊗I)Ψ_j∈K_2.
These are contractions only in the first factor, so every doubly conditioned
slice stays in the partner space K_2.

The positive squared overlaps preserve locality: at the product each Ψ_jk is a
scalar multiple of X_2 of norm c=1/√(d_A d_E). If ε=‖Ψ−X_1⊗X_2‖HS<c, each slice
changes by at most ε and has norm at least c−ε>0. Its normalization lies within
2ε/c=2√(d_A d_E)ε of the corresponding phase multiple of X_2. Given a
local-minimum radius δ around the phase orbit of X_2, choose ε<min{c,δc/2}. All
normalized slices then lie in that neighborhood simultaneously, and every
mixture weight below is positive.

For a nonzero pure vector u let ρ_S(u) denote its normalized marginal on S. Put
ρ=ρ_{A_1A_2}(Ψ), λ_j=‖Ψ_j‖² and μ_{k|j}=‖Ψ_jk‖²/λ_j. Partial trace gives ρ=Σ_j
λ_j ρ_{A_1A_2}(Ψ_j) and ρ_{E_2}(Ψ_j)=Σ_k μ_{k|j}ρ_{E_2}(Ψ_jk), with Σ_j λ_j=Σ_k
μ_{k|j}=1. The complementary marginals of each pure slice share their nonzero
eigenvalues: exchange A_1A_2 with E_2 for Ψ_j, and E_2 with A_2 for Ψ_jk.

Use the concave spectral functional Φ(ρ)=Tr ρ^α for 0<α<1, Φ(ρ)=−Tr(ρ log ρ) at
α=1, Φ(ρ)=−Tr ρ^α for 1<α<∞, and Φ(ρ)=−λ_max(ρ) at α=∞. Each is insensitive to
extra zero eigenvalues and is a strictly increasing function of the chosen
entropy. Concavity on the two finite mixtures and the complementary-marginal
identities yield Φ(ρ)≥Σ_jk ‖Ψ_jk‖² Φ(ρ_{A_2}(Ψ_jk))≥Φ(X_2X_2*), using local
minimality at every normalized slice. Since X_1 is rank one, the value at the
base product is Φ(X_2X_2*), proving local minimality.

If X_2 is strict modulo phase and the product entropy has equality, the
positively weighted slice values must all equal the value at X_2. Hence every
Ψ_jk is a scalar multiple of X_2. Recombining the slices gives Ψ=Y⊗X_2;
contraction against the unit vector X_2 gives Y∈K_1 and ‖Y‖HS=1. Entropy
additivity at this product makes equality equivalent to H_α(YY*)=0, which for
every stated order is equivalent to rank Y=1. Conversely every such nearby
product has equality, proving the exact locus and the strictness criterion.

The formalization target uses finite orthogonal expansions for partial trace,
complementary marginals of pure states, and concavity on two finite mixtures; it
avoids differentiability at zero singular values. This settles the rank-one case
of Yang–Gour's source question. The higher-rank case in which both ranks exceed
one and neither factor has quadratic growth remains open beyond the separate
sufficient cases described here.

## Mixed-form sufficient criterion for 2/3≤α<1

For two normalized local minima, let the mixed tangent space be
`(K_1∩X_1^⊥)⊗(K_2∩X_2^⊥)`. Suppose the regular quadratic form of
the product is positive definite on mixed directions with zero
null–null compression. Then the product remains a local minimum for
`2/3≤α<1`. The product is strict modulo phase if both factors are
strict. The curvature condition follows from Yang–Gour's coefficient
comparison when either factor has quadratic growth. Thus one such
factor suffices with an arbitrary local minimum in the other factor,
including singular minima with flatter growth. The mixed-form criterion
itself requires neither factor to have quadratic growth and remains a
separate sufficient case.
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

## One-factor quadratic growth for every 1/2<α<1

A [shorter independently derived fixed-factor
proof](https://github.com/the-omega-institute/trureturing-requests/issues/1782#issuecomment-7499134951)
gives the same one-factor theorem.

**Paper theorem.** Fix `1<p=2α<2`. Let `X_i` be Hilbert–Schmidt unit
local minima of `f_p(T)=Tr|T|^p` on the unit spheres of finite-dimensional
complex-linear rectangular matrix spaces `K_i`. Write `q_i=f_p(X_i)`.
Projective quadratic growth at `X_i` means that, for some `c,ε>0`,

```text
f_p(Y) − q_i ≥ c dist_HS(Y,𝕋X_i)²
    (Y∈K_i, ‖Y‖HS=1, dist_HS(Y,𝕋X_i)<ε),
𝕋X_i = {λX_i : |λ|=1}.
```

If either factor has this growth, then `X_1⊗X_2` is a local minimum
on the unit sphere of `K_1⊗K_2`, at arbitrary rank. If both factor
minima are strict modulo phase, so is the product. The partner may have
growth flatter than quadratic. By
[Yang–Gour, Theorem 15](https://arxiv.org/pdf/2612.06433v1), group all
quadratic-growth factors into one quadratic-growth factor and apply this
two-factor theorem to the possible remaining factor. Thus any finite
number of local minima tensorize when all but at most one have quadratic
growth. The product is strict modulo phase if every factor is strict.
[Proof and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1782#issuecomment-7499025404)

Assume the first factor has quadratic growth. Use Hilbert–Schmidt norms
and real Hilbert–Schmidt pairings unless marked otherwise. In moving Schmidt coordinates a nearby unit
matrix is `(U⊗V+W)/√(1+‖W‖²)`, where `U,V` are unit and
`W∈(K_1∩U^⊥)⊗(K_2∩V^⊥)`. Put `F=f_p(U)f_p(V)` and
`δ_1=f_p(U)−q_1`, `δ_2=f_p(V)−q_2`. Smoothly split the factor
singular clusters as `U=A_1⊕B_1`, `V=A_2⊕B_2`, with invertible
large blocks `A_i` and `B_i→0`. Let `B=B(U,V,W)` be the product's
small singular block in smooth row and column frames, `B_0=B(U,V,0)`
and `E=B−B_0=L_{U,V}W+O(‖W‖²)`, where `L_{U,V}` is compression
to the product small row and column spaces at `W=0`. Set

```text
J(T) = U_T diag(σ_j(T)^(p−1)) V_T*   for an SVD of T,
D_p(B,B_0) = f_p(B) − f_p(B_0) − p⟨J(B_0),B−B_0⟩.
```

Yang–Gour's coefficient comparison, Lemmas 7, 13 and 14 and the argument
of Theorem 15 give positive regular curvature on mixed directions in
`ker L` at the base: the first factor has positive regular curvature,
the second nonnegative curvature. Strong convexity of the small cluster
absorbs the negative compression term while retaining half its Bregman
divergence. Uniformly near the base, for some `κ>0`,

```text
f_p(U⊗V+W) − F(1+‖W‖²)^(p/2)
  ≥ p⟨J(U)⊗J(V),W⟩ + κ‖W‖² + (1/2)D_p(B,B_0).
```

Let `G_2` be the orthogonal projection of `J(V)` onto `K_2∩V^⊥`;
stationarity gives `‖G_2‖=o(1)`. The smooth large-block derivative
costs at most `(κ/4)‖W‖²+o(1)δ_1` by first-factor quadratic growth.
For the small derivative, pinch the product small block to the matched
partition `(small factor 1⊗all factor 2)⊕(large factor 1⊗small factor 2)`.
Here `(B_0)_11=B_1⊗V`. Convexity and the block-diagonal base and gradient
give `D_p(B,B_0)≥D_p(B_11,B_1⊗V)` even for rectangular blocks.
Retain this divergence at the scale `b=‖B_1‖`: for `‖T_0‖≤Cb`,
`‖S‖≤ε b^(p−1)` and `0≤ε≤1`, the scaled Fenchel estimate is

```text
(1/2)D_p(T,T_0) + ⟨S,T−T_0⟩ ≥ −C'ε² b^p.
```

For `b=0`, `S=0`. For `b>0`, scale by `b` and use the locally Lipschitz
gradient of the conjugate of `f_p/2`, a constant multiple of the Schatten
`p'`-power with `p'=p/(p−1)>2`. Apply the estimate with
`T=B_11`, `T_0=B_1⊗V` and `S=pJ(B_1)⊗G_2`.
Replacing `(L_{U,V}W)_11` by `E_11` costs an absorbable
`O(b^(p−1)‖G_2‖‖W‖²)`. The remaining negative cost is
`C‖G_2‖²b^p=o(1)δ_1`, since the large factor-1 objective has a
stationary smooth restriction and quadratic growth gives `b^p≤Cδ_1`.
This retains the first factor's scale throughout, for every `1<p<2`.
After normalization, absorb the error into the nonnegative increment
`F−q_1q_2=q_2δ_1+q_1δ_2+δ_1δ_2`, leaving a positive multiple of
`‖W‖²`. This proves local minimality and, when both factors are strict,
strictness modulo phase.

The same coefficient-matrix dictionary gives the theorem for arbitrary
finite-dimensional channel pairs throughout the open interval `1/2<α<1`.
The general case with neither factor having
quadratic growth is not settled by this one-factor theorem.
