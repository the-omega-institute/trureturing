---
bibkey: morellihuber2026linearentropies
authors: Simon Morelli and Felix Huber
year: 2026
title: All the linear entropies of three quantum systems
doi: 10.48550/arXiv.2612.17074
url: https://arxiv.org/abs/2612.17074v1
claim: The paper determines the closed convex hull of three-party marginal linear entropies and asks about polyhedrality for more parties.
strata_touched:
  - D5/S3/Quantum/EnvironmentRecords
license: citation-only
triage: anchor
---

## Source and observations

For a finite-dimensional multipartite state, the linear entropy of a
marginal is one minus its purity. Local swap measurements on two copies
give the purities. Equations (2)–(5) and (18)–(20) give the three-party
inequalities. Section VI asks whether the closed convex hull in arbitrary
finite local dimensions is polyhedral for more parties.
[Morelli–Huber](https://arxiv.org/html/2612.17074v1)

## Four-party exclusion certificate

Add a purifier $E$ to a state on $A,B,C,D$. Set singleton purities
$P_B,P_C,P_D$ and pair purities $P_{AB},P_{AC},P_{AD},P_{BC},P_{CD},P_{CE}$
to $1/3$. Set all other singleton and pair purities to zero, and extend by
complementarity. After any pair of parties is merged, the resulting
four-block vector is a mixture of three product-GHZ limit signatures.
The full five-party shadow tests also hold.

Let $p$ collect the 15 nonempty marginal purities on $A,B,C,D$ in
increasing binary-mask order. Every actual vector and every point in the
closed convex hull satisfy
\[
13-(-14,-1,2,4,10,7,0,4,7,-1,4,2,-5,-3,-5)\cdot p\ge 1/25.
\]
The left side is a sum of fifteen active slacks at the rational point.
The inverse of their coefficient matrix bounds the supremum distance to
the point by the slack sum. Audenaert's Schatten two-norm inequality
excludes the radius-$1/64$ cube for actual states. A second certificate
uses nine active constraints to bound both $P_B$ and $P_D$ in terms of
the slack sum and $P_{BD}$. Substituting those bounds into Audenaert's
inequality gives the stronger offset $1/25$. Both offsets hold under
convexification and closure. The exact rational certificate checks the
ten coarsenings, shadow tests, and inverse bound.
[Nine-constraint certificate](https://github.com/the-omega-institute/trureturing-requests/issues/1977#issuecomment-7616147748)
[Audenaert](https://arxiv.org/abs/0705.1276) · [Proof and certificate](https://github.com/the-omega-institute/trureturing-requests/issues/1977)

## Sharp bound from the purity of the AB marginal

Set $F=\tau_A+\tau_{ACD}-\tau_{AC}-\tau_{AD}$. For every vector in
the closed four-party hull, $F\le\tau_{AB}$. For a finite state with
$b=\operatorname{rank}\rho_B$ and $r=\operatorname{rank}\rho_{ABCD}$,
the stronger inequality is $F\le (1-1/(br))\tau_{AB}$.

The rank-one partial-trace inequality in Costa Rico–Wolf,
Proposition 11 at exponent two, extends to arbitrary complex
matrices when the Hilbert–Schmidt norm on the right is replaced by
the trace norm. This follows by reducing rank at fixed trace norm
and complex trace. After polarization, the second exterior power
bounds the off-diagonal contributions to $F$ in a pure ensemble of
$\rho_{ACD}$. Its diagonal contributions are nonpositive. Tracing
out $B$ from a spectral ensemble of $\rho_{ABCD}$ gives at most
$br$ terms and average pure-state $A$ linear entropy at most
$\tau_{AB}$.

To see sharpness at fixed $b,r$, split $D$ into factors of dimensions
$b$ and $r$. Take a maximally entangled pair of dimension $a$ on $AC$,
a maximally entangled pair between $B$ and the first factor of $D$,
and the maximally mixed state on the second factor. Then for $a\ge2$,
\[
\frac{F}{\tau_{AB}}
=\left(1-\frac1{br}\right)\frac{1-1/a}{1-1/(ab)}.
\]
This approaches the coefficient as $a$ grows. Taking $b=1$ and
$r$ unbounded proves dimension-free sharpness. All quantities
in the bound are static marginal purities.

A rational point passes all the grouped hull tests and full shadow
inequalities with $\tau_{AB}=0$ and $F=2/5$.
[Sharp proof and Lean targets](https://github.com/the-omega-institute/trureturing-requests/issues/1977#issuecomment-7618101074) ·
[Rank-one source](https://arxiv.org/html/2507.18278v1#Thmproposition11) ·
[Rational certificate](https://github.com/the-omega-institute/trureturing-requests/issues/1977#issuecomment-7616191008)

## Exact limiting profiles at vanishing singleton purities

Write $p_S$ for the purity on cut $S$ of a five-party pure state,
including the purifier of the original four parties. As all five
singleton purities tend to zero, the possible limiting pair purities
are exactly the nonnegative vectors with
\[
\sum_{i<j}\sqrt{p_{ij}}\le 1.
\]
The corresponding face of the closed convex hull is the simplex
$\sum_{i<j}p_{ij}\le 1$. The same characterization applies to
$n=2k$ or $2k+1$ pure parties for $k\ge2$, after setting all nonempty
cut purities of size less than $k$ to zero and taking one coordinate
per cut of size $k$ up to complementation.

Fix a positive spectral cutoff on each retained marginal. For
overlapping cuts, the norm of the product of their spectral
projections is bounded by the operator norm of the state on the
intersection times the inverse cutoff squared. For disjoint
distinct cuts in the odd-party case, the remaining singleton
gives the same upper bound on the expectation of the product.
These bounds make the projected state vectors asymptotically
orthogonal. The sum of the retained spectral masses is then at
most one in the limit. Removing the cutoff gives the square-root
constraint. To realize an allowed profile, superpose locally
labelled products of GHZ states with branch weights equal to
the square roots of the target coordinates. The all-party GHZ
branch absorbs the remaining weight.
[Proof and Lean targets](https://github.com/the-omega-institute/trureturing-requests/issues/1977#issuecomment-7619663853)

## Facets and constructions for partition purity vectors

In five pure parties, the convex hull of the 52 partition signatures
has dimension 15 and 1,463 facets in 43 permutation orbits. Two exact
double-description enumerations agree on the primitive integer rows.
The symmetric facet is valid for all finite-dimensional states:
\[
\sum_i p_i - \sum_{i<j}p_{ij}\le 1.
\]
Choose local eigenbases of the one-party marginals and take two
independent draws from the joint measurement distribution. The site
collision probabilities are $p_i$. The joint collision probabilities
at two sites are the purities of the dephased pair marginals and are
bounded by $p_{ij}$. If $N$ sites collide, $N-\binom N2\le 1$.
The deficit includes the squared Hilbert–Schmidt norms of the
discarded pair coherences and the nonnegative expectation of
$(N-1)(N-2)/2$. The facet is saturated by limiting purity profiles.

For any five-cycle $C$ on the pure parties, the inequality
\[
\sum_i p_i + \sum_{ij\notin C}p_{ij} - 3\sum_{ij\in C}p_{ij}\le 3
\]
holds in arbitrary finite local dimensions. At each site, refine the
two-copy swap using the projector $M_i$ onto pairs of identical
eigenbasis vectors of the marginal. For the swap $F_i$, the operator
$D_i=F_i-M_i$ has zero expectation. For disjoint site sets $S,T$,
the expectation of $\prod_{i\in S}D_i\prod_{j\in T}M_j$ is a sum of
squared matrix entries of $\rho_{S\cup T}$, hence is nonnegative.
Global purity permits only outcomes with an even number of local
antisymmetric results. An integer certificate on all 122 such
outcomes bounds the cycle expression by three.

The symmetric inequality and its cycle counterpart define 13
facets of the closed quantum purity hull. Each has 15 saturating
partition signatures of affine rank 14 in dimension 15.
[Exact enumeration](https://github.com/the-omega-institute/trureturing-requests/issues/1977#issuecomment-7620199135)
· [Symmetric proof](https://github.com/the-omega-institute/trureturing-requests/issues/1977#issuecomment-7620906060)
· [Cycle proof and integer certificate](https://github.com/the-omega-institute/trureturing-requests/issues/1977#issuecomment-7621285714)

A five-party state supported on at most five strings in an
orthonormal product basis has an exact partition mixture. The local
swap calculation groups unordered pairs of basis strings by their
local pairs of labels. With this support size, at most one four-string
rectangle contributes interference between distinct pairs. A
partition identity for its smaller block, of size at most two,
gives nonnegative weights for arbitrary complex amplitudes.
For six pure parties the state with amplitudes $(1,1,1,-1)/2$
on $000000,111000,000111,111111$ lies outside the partition polytope.
Its value on a separating partition facet is $17/4$ with upper
bound $4$, verified on all 203 signatures.
[Constructive proof and six-party certificate](https://github.com/the-omega-institute/trureturing-requests/issues/1977#issuecomment-7620510815)

## Purity inequalities from conditional swaps

If $\sum_S c_S p_S\le b$ holds for the pure states on a collection of
sites, it induces an inequality on those sites together with a new
site or block $B$,
\[
\sum_S c_S(p_S+p_{S\cup B})\le b(1+p_B).
\]
The operator $I+F_B$ is a positive sum of projectors onto vectors
$z\otimes z$. A finite fourth-root phase average gives this
decomposition after adding the diagonal basis projectors.
Contracting a double copy against each such vector gives a double
copy of a conditional pure state. The same argument transfers
inequalities valid for mixed states by conditioning positive
density matrices.

Applying this transfer to Morelli–Huber Eqs. (2) and (4), then
using purity complementarity, proves the five-party facet orbits
indexed 16 and 22 in the exact enumeration. Five other orbits,
indexed 18, 20, 25, 29, and 34, follow from the polarized operator
inequalities (7) and (8). A separable effect on either unused
site leaves positive conditional matrices in the two copies on
the three sites under test. Combine these conditional expectations
with the squared-entry moments of $D_S M_T$ and the even parity
of the local swaps. The resulting rational certificates verify
all seven rows. Their tight partition signatures have affine rank
14, making their 310 relabelings facets of the closed quantum
purity hull.
[Proof and exact certificates](https://github.com/the-omega-institute/trureturing-requests/issues/1977#issuecomment-7622915401)

## The distinguished-party inequality under cut constraints

For a pure state on five sites, trace out the distinguished site $D$
to obtain a four-party state $\rho$. The slack in
$\sum_{i<j}p_{ij}\le 1+\sum_i p_i+4p_D$ becomes
\[
Q(\rho)=1+\sum_{|S|=1}p_S(\rho)-\sum_{|S|=2}p_S(\rho)
        -\sum_{|S|=3}p_S(\rho)+5p_{\mathrm{full}}(\rho).
\]
It is nonnegative on the convex hull of states separable across
any two-against-two cut and states with positive partial transpose
across at least two distinct bipartitions. This permits arbitrary
finite local dimensions and arbitrary marginal spectra within
these classes.

The polarized swap expression $B(X,Y)$ has eigenvalues $8$ and $-8$
in the sectors with two and three antisymmetric swaps, respectively,
and zero in the other sectors. When $X$ and $Y$ each have positive
partial transpose across a distinct bipartition, this expression
decomposes into terms that are positive after transposing the
corresponding subsystems of each copy. The sites transposed in
exactly one copy turn each local swap in these terms into a positive
rank-one operator. The three possible cut pairings give exact
identities on the 16 local sign choices. Two inputs separable across
the same two-against-two cut satisfy the polarized inequality by
bounding their marginal overlaps and checking a bilinear function
at four rectangle corners. Expanding over the mixture proves
$Q(\rho)\ge 0$. The unrestricted inequality remains open.
[Proof and exact verifier](https://github.com/the-omega-institute/trureturing-requests/issues/1977#issuecomment-7625737957)

## Pure-cut faces

For pure states, the face at purity one on a specified cut is the
convex hull of products of smaller purity vectors. A purity defect
$\delta$ puts the purity vector within $2\sqrt{\delta}$ of this face in
the supremum norm, via the dominant Schmidt product and trace-distance
contraction. The binary purity vectors are exactly the partition
signatures, where a purity is one precisely on a union of blocks.
For five pure parties every purity-one face is therefore generated by
these signatures. Polyhedrality of the full four-party hull remains open.
[Proof and Lean targets](https://github.com/the-omega-institute/trureturing-requests/issues/1977)
