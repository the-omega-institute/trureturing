---
bibkey: tsukamototsutayayoshinaga2020indexgrowth
authors: Masaki Tsukamoto, Mitsunobu Tsutaya, and Masahiko Yoshinaga
year: 2020
title: 'G-index, topological dynamics and marker property'
doi: null
url: https://arxiv.org/abs/2012.15372v1
claim: 'Problem 7.1 asks for a fixed-point-free system with linear periodic index growth for all sufficiently large primes, and asks the analogous coindex and connectivity questions.'
strata_touched: []
license: citation-only
triage: anchor
---

# Periodic index growth

An $E_d\mathbb Z_p$ space is a free, $(d-1)$-connected finite simplicial
complex of dimension $d$. A map from this space into the $p$-periodic
points gives coindex at least $d$. The opening of Section 3 gives the comparison with index. Problem 7.1 asks for a linear lower bound in this setting.
[Definitions and Problem 7.1](https://arxiv.org/html/2012.15372v1#S7)

Shi and Tsukamoto prove divergence of the coindex for a circle shift
by an inverse-limit argument. They explicitly leave the rate open.
[Theorem 1.3](https://arxiv.org/abs/2103.11654v1)

The analytic construction in the periodic-index dossier uses the barycentric
coordinates of the independence complex of a cycle. Its orbit name takes values in the source paper's
circle shift $\mathcal Y$. The construction gives linear coindex and
index bounds. [Proof and request #1016](https://github.com/the-omega-institute/trureturing-requests/issues/1016)

The connectivity version also has a paper proof. For every prime $p\ge5$,
put $d_p=\lfloor(p-2)/3\rfloor$. One compact metrizable fixed-point-free
system has $P_p(X)$ equivariantly homeomorphic to $S^{d_p}$ with the
scalar cyclic action. Embed each sphere at an isolated tag $1/p$.
For each positive step $j$, the $j$th observation sampled at that step
takes values in the fixed-point-free circle shift when $p>j$.
Closedness carries this constraint to tag zero and excludes all periodic
points there. The exact connectivity is $d_p-1$.
[Proof and formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1016)

For a fixed-point-free base $B$ embedded in a finite cubical shift,
restrict Shi's factorial inverse limit to the inverse image $Y$ of
$B$, after coding a finite window into a torus alphabet. The resulting
system is free, has $\operatorname{mdim}(Y)=\operatorname{mdim}(B)$,
and satisfies
\[
\limsup_{\substack{p\to\infty\\ p\text{ prime}}}
\frac{\operatorname{coind}_p P_p(B)}{p}
\leq \operatorname{Ddim}(Y)\leq N,
\]
where $N$ is the torus alphabet dimension. At stage $m$ and prime
$p>m$, the torus covering has deck group of order coprime to $p$.
This allows the equivariant lifting of simply connected join models.
A finite-stage cover gives an orbit map into a cyclic product of
simplices whose face dimension is bounded by the orbit-summed cover
order. A base of mean dimension strictly below the displayed limsup
would give the strict gap in Shi's §10(3).
[Shi's inverse limit and open problem](https://arxiv.org/html/2607.27880v1#S10)
[Quantitative reduction and formalization request](https://github.com/the-omega-institute/trureturing-requests/issues/1016#issuecomment-7300198702)

A direct Fourier construction gives a free subshift of the circle
without the marker property. For $0<c<a<1$, choose a symmetric closed
spectral set of measure $a$ avoiding rational frequencies. Sections of
the prime-periodic cube by the corresponding Fourier subspaces have
skeleta of dimension $\lfloor cp\rfloor$ with at least that much
cyclic coindex. Their circle-valued orbit names use the normalized
positive part of the Fourier signal. In a periodic limit, the positive
part would be periodic. On each arithmetic progression the signal is
a bounded coboundary, so such a positive part must vanish. The remaining
increments give an irrational rotation, ruling out a periodic limit.

The cyclic coindex rules out height-$h$ markers for $1/h\leq c$ and
gives $\operatorname{Ddim}\geq c$ on the limit. The circle alphabet
bounds $\operatorname{Ddim}$ by $1$. Fourier block covers give
$\operatorname{mdim}\leq a$. The strict dimension comparison remains
open for this construction.
[Circle subshift proof and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1016#issuecomment-7300533224)

For a clopen time tower over $(X,T)$ with positive integer roof
$\tau$, dynamical dimension has a weighted cover formula
\[
\operatorname{Ddim}(X^\tau,T^\tau)
= \sup_{\mathcal U}\inf_{\mathcal W\succ\mathcal U}
  \sup_{\mu\in\operatorname{Prob}(X,T)}
  \frac{\int\operatorname{ord}(\mathcal W,x)\,d\mu(x)}
       {\int\tau\,d\mu}.
\]
Simultaneous cover refinements distribute the pointwise order
over the levels using perturbed scores on the cover simplex.
Barycentric stars in a product of simplices combine level covers
in the reverse direction. For a constant roof, both dynamical and
mean dimension divide by the height. The Fourier circle system
above is connected because every Hausdorff cluster of its periodic
models contains the same irrational-rotation subsystem. Thus every
continuous integer roof on that system is constant.
[Weighted tower proof and formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1016#issuecomment-7301028333)

Positive threshold clipping in the circle construction gives
$\operatorname{mdim}\leq 20/39$ with $\operatorname{Ddim}\geq 1/2$
and no height-two marker. More generally, clipping at threshold
$\tau$ bounds mean dimension by $\min(a,1/(1+\tau))$ when
$0\leq\tau<\min(1,(a-c)/(1-a+c))$. Prime coindex forces blocks
with at least $\lceil cn\rceil$ clipped coordinates above a fixed
positive margin, so counting active coordinates alone cannot
establish a strict gap. A separate projection of the marker
complex onto a Fourier sphere lowers the sufficient coindex
density for the height-two marker obstruction to $1/3$.
[Threshold and occupancy estimates](https://github.com/the-omega-institute/trureturing-requests/issues/1016#issuecomment-7301137045)
[Fourier marker projection](https://github.com/the-omega-institute/trureturing-requests/issues/1016#issuecomment-7301242258)

The raw Fourier cube sections and their growing skeleta both
converge to the full unit box of bounded signals with spectrum
in the closed set $F$. A squared-sinc window preserves the unit
bound in periodicization and confines the grid frequencies to a
$1/p$ neighborhood of $F$. The mean dimension of the raw shift
is exactly the Lebesgue measure of $F$.
[Norm-preserving periodization](https://github.com/the-omega-institute/trureturing-requests/issues/1016#issuecomment-7301199547)

Uniform rigidity forces approximate prime-periodic coindex density
to vanish in any fixed-point-free target. A finite family of
observables detects separation from the first shift. A common
approximate return confines enough Fourier energy to an arbitrarily
narrow neighborhood of the return frequencies. The nonzero modes
in that neighborhood give a free cyclic sphere whose dimension
bounds coindex. This also applies to equicontinuous targets.
[Uniform rigidity obstruction](https://github.com/the-omega-institute/trureturing-requests/issues/1016#issuecomment-7301238175)

The zero-threshold clipped circle model has mean dimension exactly
$|F|$. More generally this equality holds whenever the clipping
threshold lies below a uniform positive boundary maximum of the
periodic Fourier sections. Each finite block has a continuous exact
lift into the skeleton, obtained by unique linear optimization in
its fibers. On a convex body with uniform boundary margin, a fine
clipped-coordinate map must have dimension at least the dimension
of that boundary. The proof uses degree on the radial sphere.
The one-sided polytope $t_i\leq 1$ gives the equality for every fixed
threshold below $1$. A positive convolution kernel supported in
spectral space away from $F$ bounds the coordinates below, and
every boundary point reaches $1$.

The factorial extension also preserves the mod-$p$ cohomological
index lower bound from approximate periodic models. Pull back the
sliding-sum covering to the model source. The induced covering on
orbit quotients has degree prime to $p$, so cohomological transfer
preserves nonzero pullbacks from $H^*(BC_p;\mathbb F_p)$.
This removes the simple-connectivity condition required by a direct
equivariant lift of the source map.

For deleted-pair models with fixed positive separation and
$\operatorname{mdim}(B)<D/2$, block compression gives the required
swap-equivariant map into $S^{Dp-1}$. The cyclic subgroup has a
fixed target vector. If the source is a free finite
$C_p\times C_2$-complex of dimension at most $Dp$, the two Sylow
restrictions force the primary section obstruction to vanish.
Higher obstructions and the strict finite dimension gap remain open.
[Proofs and formalization targets](https://github.com/the-omega-institute/trureturing-requests/issues/1016#issuecomment-7301891616)

## Exact Fourier indices and the metastable deleted-pair obstruction

For the admissible Fourier polytope models with \(k_p\)-skeleton
\(A_p\) and clipped circle-name image \(Y_p\), both the mapping
coindex and the mod-\(p\) cohomological index of each space
equal \(k_p\). The skeleton is \((k_p-1)\)-connected.
The circle-name map is Lipschitz at each fixed prime with
positive normalizer, so the image has covering dimension
at most \(k_p\). The image is free, and its classifying map
factors through a \(k_p\)-dimensional free join model.
Naturality gives the reverse index bounds. Using this
cohomological index on the same models preserves the existing
asymptotic density.

For the separated deleted-pair models above, assuming
\(\operatorname{mdim}(B)<D/2\), the block compression supplies
an antipodal map for the swap subgroup \(C_2\). The cyclic
subgroup \(C_p\) fixes a vector in
\(W_p=\mathbb R[C_p]^D\otimes\operatorname{sign}\).
The associated rank-\(Dp\) bundle over \(E_p/(C_p\times C_2)\)
therefore admits sphere sections after covers of degrees \(p\)
and two. Crabb's stable transfer gives annihilation of its
stable cohomotopy Euler class by powers of each covering degree.
The transfer of the unit differs from the degree by a
nilpotent term in the finite CW base. Coprimality yields zero
stable Euler class in every finite source dimension.
Crabb's section theorem consequently gives an actual
\(C_p\times C_2\)-equivariant map \(E_p\to S(W_p)\)
when \(\dim E_p\leq2Dp-3\), for all sufficiently large odd
primes. A no-map construction within this mechanism would
have to use an unstable obstruction above this range.
The finite strict-gap question remains open.
[Crabb, Propositions 4.1–4.2](https://arxiv.org/html/2208.09637v2#S4)
· [Full proofs and formalization targets](https://github.com/the-omega-institute/trureturing-requests/issues/1016#issuecomment-7368361680)

## Constraints on a finite positive dynamical dimension gap

In a cubical subshift, let
\(a_j(t)=\sup_\mu\mu\{x:x_0^{(j)}=t\}\), with the supremum
over invariant probability measures.
If a finite cover has dynamical dimension at least \(c>0\),
choose a finite window \(F\) and a cylinder Lebesgue number
\(\eta\), then \(q\geq2\) with \(3/(2q)<\eta\).
Writing \(m=d|F|\), some scalar alphabet coordinate has
\[
a_j(t)\geq c/[2^{m-1}m(q-1)]
\]
throughout an open interval of levels. A closed grid cover
has multiplicity \(2^k\) where \(k\) cuts meet. Vary every
cut within its disjoint band and use uniform closed-cover
thickening to derive the bound. Ergodic measures can witness
each level and there must be uncountably many such witnesses.
This applies to every finite cubical recoding; atom capacities
alone do not imply a positive gap.

If countably many closed invariant SBP subsystems have union
of full measure for every invariant measure, the whole system
has SBP and dynamical dimension zero. Null-boundary basis
shrinkings give a dense set of continuous functions with
uniformly small zero bands on each piece. Tietze extension
and Baire category give simultaneous zero-capacity level
sets throughout the countable family, and invariant
restrictions to disjoint successive pieces pass to each
invariant measure on the whole system.

For the actual Dranishnikov–Levin isometric system, a factor
with dynamical dimension less than \(k/2\) has a point fixed
by its \(p^{k-1}\)-st iterate. Shi's sharp cubical embedding
theorem and the quantitative orbit-name collapse in
Dranishnikov–Levin give this bound. Thus a free inverse
limit of its factors must have unbounded stage dynamical
dimension. For homeomorphisms \(R\) and integers \(b\geq1\),
\[
\operatorname{Ddim}(R)\leq\operatorname{Ddim}(R^b)
   \leq b\operatorname{Ddim}(R).
\]
The upper bound uses a cover-join refinement and averaging
an \(R^b\)-invariant measure over \(b\) successive translates.
Consequently every nonzero time map of the constant suspension
of the Dranishnikov–Levin example has mean dimension zero.
Its dynamical dimension is zero at irrational times and
infinite at rational nonzero times. The finite strict-gap
question remains open.
[Dranishnikov–Levin](https://arxiv.org/abs/2508.14628v1)
· [Shi, sharp embedding theorem](https://arxiv.org/abs/2609.05664v1)
· [Proofs with reviewed null-boundary repair](https://github.com/the-omega-institute/trureturing-requests/issues/1016#issuecomment-7370781058)

## Countable closed invariant sums at arbitrary real dimension bounds

Let \(F_n\) be nonempty closed invariant subsystems of a nonempty
compact metrizable system \((X,T)\). If every invariant probability
measure gives \(\bigcup_nF_n\) full mass, then
\[
\operatorname{Ddim}(X,T)=\sup_n\operatorname{Ddim}(F_n,T|_{F_n}).
\]
The equality includes arbitrary finite real bounds and infinity.
The Ostrand–Kolmogorov cover lemma gives dense wall-avoidance
constraints for each piece through bounded Tietze extensions.
Upper semicontinuity of the integrated wall counts and compactness
of invariant measures give open constraints. Baire category yields
a simultaneous continuous map for all pieces. Restricting every
invariant measure to the disjoint successive pieces preserves the
same bound. Brickwall covers and uniform closed-cover thickening
then supply one finite open refinement for every prescribed cover.

If the two dynamical dimension invariants agree on each piece,
then they agree on the entire system, including pieces of positive
mean dimension. The same conclusion holds for surjective sequential
inverse limits of such systems when all coordinate projections have
continuous, possibly nonequivariant, sections. Thus a strict gap
cannot arise solely from a universally full countable family of
closed equality systems or such inverse limits. The free finite
strict-gap existence question remains open.
[Meyerovitch, Lemmas 2.2 and 2.5](https://arxiv.org/html/2601.13161v3)
· [Complete proof and independent mathematical review](https://github.com/the-omega-institute/trureturing-requests/issues/1016#issuecomment-7376923409)

## Finite-dimensional invariant bases and bounded-growth isometric systems

Let \(\pi:X\to B\) be an invariant continuous surjection onto a compact
metrizable space, so \(\pi T=\pi\). If \(d=\dim B<\infty\) and
\(C=\sup_b\operatorname{Ddim}(\pi^{-1}(b))<\infty\), then
\[
C\leq\operatorname{Ddim}(X)\leq(d+1)C+d.
\]
The overlap formula for consecutive intervals of partition-of-unity
weights leaves at most \(d\) interpolated wall coordinates. Compactness
of the invariant measure graph, fiber disintegration and closed-cover
thickening preserve the uniform estimate. When \(d=0\) the formula is
exact. If every invariant fiber has zero mean dimension, compactness
and subadditive block-cover estimates give zero total mean dimension.

Every free isometric system whose natural orbit-closure quotient is
finite-dimensional has the small boundary property. Sparse high-order
character coordinates and a fixed spectral approximation give finite
factors of bounded dimension. Their exact-support strata have either
free finite-dimensional dynamics or large common finite periods. The
closed-sum theorem and the exact periodic dimension formula give
arbitrarily small bounds for any prescribed cover of the original space.

For the product of spheres \(S(\mathbb C^{n_i})\) with rotations of
orders \(p^i\), the system is free and isometric, with zero mean dimension,
and
\[
\operatorname{Ddim}(X)\leq\liminf_m p^{-m}\sum_{i\leq m}(2n_i-1).
\]
In particular \(n_i=\lceil ap^i\rceil\), \(a>0\), yields upper bound
\(2ap/(p-1)\). Establishing a positive lower bound for such controlled
products remains open.
[Full comparison proofs and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1016#issuecomment-7377452899)

## Scalar-collapse and Euler obstructions for cyclic sphere products

For the free sphere product with coordinate rotations of orders
\(p^i\), scalar orbit collapse for every continuous real observable
is equivalent to nonexistence of equivariant maps from every finite
stage to the reduced real regular representation sphere. A cofinal
sequence of such nonmaps suffices. Explicit normalized power-coordinate
maps show that collapse requires
\(n_i\geq\lfloor(p^i-1)/2\rfloor+1\) for every \(i\). In particular
all ceiling families \(n_i=\lceil ap^i\rceil\) with \(0<a<1/2\)
fail this scalar-collapse condition.

For odd \(p\), the complex-oriented Euler class of the reduced real
regular representation vanishes on the stage quotient whenever
\(m(p-1)\geq2n_1\). In the representation ring
\(\mathbb Z[t]/(t^{p^m}-1)\), the product of the half set of Euler factors
has exact order \(m(p-1)/2\) in the ideal
\((1-t^{p^{m-1}})\). The first sphere annihilates the \(n_1\)-st
power of this ideal on the quotient. The corresponding full Euler
product gives the complexified vanishing for every prime, including
2. This leaves the higher equivariant obstructions open, including
on the bounded-growth range of the finite strict-gap problem.
[Proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1016#issuecomment-7378250803)

## Actual real and chromatic Euler obstructions

For the binary cyclic sphere-product candidate, the Euler class of the actual real reduced regular representation vanishes in canonically twisted real KO at every stage \(m\ge4n_1+3\). The equivariant real spinor model retains real two-torsion. A cyclotomic divisibility estimate and the skeletal filtration of the initial sign line give the bound independently of later sphere ranks.

Under \(n_m\le A p^m\), a single sufficiently late stage threshold kills the actual Euler class in every finite-height Morava K-theory simultaneously, together with the ordinary mod-prime and rational images. The finite stable Euler map is therefore externally smash nilpotent at each such stage, with a stage-dependent exponent. Stable or actual sections and a positive dynamical-dimension lower bound remain open.
[Complete proofs and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1016#issuecomment-7383608600)
