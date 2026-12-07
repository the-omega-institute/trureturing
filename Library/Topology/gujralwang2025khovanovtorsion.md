---
bibkey: gujralwang2025khovanovtorsion
authors: Onkar Singh Gujral; Joshua Wang
year: 2025
title: A minimality property for knots without Khovanov 2-torsion
doi: 10.2140/agt.2025.25.4073
url: https://arxiv.org/abs/2310.06163v1
claim: Theorem 1 proves minimal rational reduced Khovanov rank under proper rational tangle replacement when integral unreduced Khovanov homology has no 2-torsion.
strata_touched: []
license: citation-only
triage: anchor
---

# Khovanov torsion and proper rational tangle replacement

Shumakovitch conjectures an integral Khovanov class of order two for every nontrivial knot. Gujral and Wang prove rank minimality under proper rational tangle replacement for knots without 2-torsion. Their Corollary 2 includes unknotting-number-one knots and proper rational replacements of the unknot or trefoils.
[Original conjecture](https://arxiv.org/abs/math/0405474) · [Rank-minimality theorem](https://doi.org/10.2140/agt.2025.25.4073)

## Quantitative refinement and arbitrary fixed-tangle families

Write \(r(K)\) for the rational reduced Khovanov rank and \(t_2(K)\) for the number of cyclic 2-primary factors of integral unreduced Khovanov homology, summed over gradings. For any two knots differing by a proper rational tangle replacement,
\[
t_2(K)\ge\max(0,(r(K)-r(J))/2).
\]
The coefficient is sharp. The Bar-Natan module maps satisfy \(gf=H\) and \(fg=H\). The image of multiplication by \(H\) intersected with its kernel contains one direction per torsion factor of exponent at least two. The Gujral–Wang kernel comparison therefore bounds the rank decrease by the number of exponent-one factors. The reduced and unreduced cone ranks and the integral universal coefficient formula imply the stated count bound.

For a fixed two-strand tangle admitting a knot closure \(J\), the double branched cover of its exterior has first homology \(\mathbb Z\oplus T\). Along primitive slopes \(\gamma_h=\gamma_0+2h\beta\), with \(\gamma_0,\beta\) an integral basis and \(\ell(\beta)\ne0\) in the free homology coordinate, all closures are proper replacements. Their determinants equal \(|T|\,|\ell(\gamma_0)+2h\ell(\beta)|\). Since the determinant bounds the rational reduced Khovanov rank below, the 2-primary count grows at least linearly along these slope lines. The theorem gives a determinant threshold for arbitrary knot closures in the proper replacement class. The general conjecture remains open.
[Quantitative proof and independently checked formalization target](https://github.com/the-omega-institute/trureturing-requests/issues/1402)

## Homological-degree and signed-Jones bounds

The proper rational tangle maps also give homological-degree torsion-count inequalities. If \(K\) differs by one proper rational tangle replacement from a rationally Khovanov-thin knot, then its integral unreduced order-two subgroup has dimension at least \((\det K-1)/2\). The signed Jones evaluation on the pawn and knight decomposition, together with the torsion-length bound from proper tangle maps, proves this inequality. In particular it holds for every almost-alternating knot by changing its dealternating crossing. This establishes the existence of 2-torsion when \(\det K>1\). The determinant-one almost-alternating case and the universal conjecture remain open.
[Full proof, grading conventions and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1402#issuecomment-7397465868)

## Determinant-one almost-alternating knots of nondefinite signature

The rational reduced Bar-Natan decomposition into a pawn and knights, together with the bigraded mod-two splitting of ordinary Khovanov homology, yields an extremal order-two torsion criterion. For an A-almost-alternating diagram in the precise Dasbach–Lowrance sense with negative crossing count unequal to one, a nonzero element of order two occurs in integral Khovanov homology at bidegree ((2-c_-,j_{\min}+2)). The mirrored B-almost-alternating statement holds when the positive crossing count is unequal to one.

A nontrivial determinant-one almost-alternating knot has integral Khovanov order-two torsion if its Seifert genus is not divisible by four or its absolute signature is strictly less than twice its Seifert genus. In particular this covers the determinant-one genus-at-most-three subclass, and every nontrivial almost-alternating knot of signature zero. The proof uses the extremal rational Bar-Natan knight profile, the almost-positive Rasmussen invariant, and the divisibility of the rank of a definite even unimodular Seifert lattice.

Any surviving determinant-one counterexample, after possible mirroring, is genuinely almost positive, inadequate, definite, and has positive Seifert genus divisible by four, with rational Bar-Natan knights all of length two. The independent review further excludes a type-II chosen almost-positive diagram and braid index at most three. The definite remaining class is open. Historical priority of the new subclass deduction has not been established.

[Complete proof and independent source and mathematical review](https://github.com/the-omega-institute/trureturing-requests/issues/1402#issuecomment-7399379001)

## Special cyclic bundles and the remaining almost-positive geometry

A genuinely almost-positive residual with a chosen type-I almost-alternating one-negative diagram has its dealternator at its unique negative crossing. For the standard special cyclic twist-bundle family, every nontrivial determinant-one knot has integral order-two Khovanov torsion, for all odd bundle counts and lengths. The no-length-two case uses the B-almost-alternating extremal row, and a length-two bundle admits a positive diagram. More generally an actual degree-two common neighbor of the negative-edge endpoints in the special non-Seifert checkerboard graph gives an oriented flype and positive replacement, even with arbitrary remaining networks in the diagram.

The residual higher-valence common-neighbor, noncyclic special-diagram case remains open, including general genus four. The exact rank-eight lattice example confirms that the earlier definiteness and determinant constraints alone do not exclude this case. Historical priority of the new deduction remains unverified.

[Full proofs and independent primary-source review](https://github.com/the-omega-institute/trureturing-requests/issues/1402#issuecomment-7400280808)

## Complete doubled-triangle residual subclass

In a loopless special type-I one-negative residual whose signed reduced
Laplacian is positive definite and unimodular, exactly three degree-four
vertices with all other vertices degree two force a subdivided doubled
triangle. With the negative edge and the alternative path of length
a≥3, and the two direct side edges with alternative path lengths c,e,
the determinant equals a+c+e−(a−2)ce. Determinant one forces, up to
exchanging c and e, precisely (a,c,e)=(3,2,4),(4,1,4),(6,1,2).
All three yield genus four and Jones polynomial t⁴+t⁶−t¹⁰.
The extremal Khovanov support and the universal coefficient identity
then contradict the torsion-free profile, proving an actual element
of order two. In particular the earlier E8 graph witness belongs to
the excluded class. The other genus-four cases and the general
higher-branching residual remain open.
[Complete proof and independent written audit](https://github.com/the-omega-institute/trureturing-requests/issues/1402#issuecomment-7401662676)

## Genus-four residual with at most four branching vertices

In the loopless rank-eight special type-I one-negative residual, the
full graph class with at most three branching vertices of arbitrary
valence and the class with exactly four branching vertices all of
degree four or six have order-two integral Khovanov torsion.
Exact finite network classification and independent verification cover
15 initial signed types and 33 additional higher-valence types,
with the Jones and extremal argument valid for every permitted spherical
diagram embedding. The four-branch arbitrary-valence class also has
an explicit finite bound on direct edge multiplicities via electrical
unit-edge minimality, though the bound is too large for naive exhaustion.
A surviving loopless genus-four residual must have either four
branching vertices including one of degree at least eight, or five or
more branching vertices.
[Complete proofs and independently verified extension](https://github.com/the-omega-institute/trureturing-requests/issues/1402#issuecomment-7402520566)

## Complete arbitrary-valence four-branch genus-four exclusion

Every loopless genus-four residual with exactly four branching vertices,
of arbitrary even valences, has integral Khovanov order-two torsion.
The proof exhausts the unbounded integer direct-multiplicity orthant
using positive definiteness of the signed Laplacian, exact contraction
limits, finite conductance witnesses and a strictly terminating box
decomposition. Independent exact coverage verifies 174 fixed path-pattern
symmetry classes and 9179 minimal positive-definite vectors. There are
56 determinant-one signed path networks, including 14 beyond the
previous degree-four/six classification. In each, the coefficient of
t⁶ in (V_K(t)−t⁴)/(1−t²) is positive, contradicting the required
torsion-free Khovanov profile. The proof applies to every permitted
spherical embedding. Thus any surviving loopless genus-four residual
must have at least five branching vertices.
[Complete proof and independent mathematical review](https://github.com/the-omega-institute/trureturing-requests/issues/1402#issuecomment-7403087282)

## Complete five-branch loopless genus-four exclusion

The rank-eight, positive definite, even unimodular signed-Laplacian residual
with exactly five branching vertices is excluded for arbitrary positive
edge multiplicities. Every proper positive-edge subnetwork has terminal
conductance strictly less than one, by the even dual lattice norm of any
deleted unit-edge incidence. This forces a unique common neighbor of the
negative-edge endpoints and a singleton terminal leg. An exact exhaustive
orthant cover of all 136 canonical subdivision patterns gives 364 planar
marked signed types without a guessed multiplicity bound. Construction of
actual spherical one-component diagrams and independent Jones calculations
give 39 Jones polynomials, each with a positive sixth-degree coefficient in
the necessary no-order-two-torsion quotient. The independent review
replayed the complete infinite coverage and verified the exact obstruction
for every actual embedding. The global strict deletion and potential
constraints extend to the higher-branch residual. The looped and
six-through-nine-branch cases remain open.
[Complete proof and independent audit](https://github.com/the-omega-institute/trureturing-requests/issues/1402#issuecomment-7404149911)

## Order-two Khovanov torsion for every nontrivial almost-alternating knot

Every nontrivial almost-alternating knot in the three-sphere has a
nonzero element of order exactly two in ordinary even, unreduced,
integral Khovanov homology. The independently reviewed mathematical
proof combines the earlier signed-Jones bound for determinant greater
than one with a complete analytic exclusion of the determinant-one
residual in arbitrary genus.

The latter uses the actual special type-I one-negative A-almost-alternating
diagram supplied by the extremal Khovanov and Seifert-form reductions.
Complementary signed spanning trees give determinant minus one for the
dual Laplacian, hence strict subunit terminal conductance. The first
Jones coefficient sign forces the entire reduced dual to be the union
of length-three terminal paths, with an inner bipartite forest.
Three vertex-disjoint inner edges would give conductance at least one,
so the matching number is at most two. A vertex cover of size two
leaves four elementary star configurations, whose exact conductance
inequalities imply a strictly positive second relative Jones
coefficient, contradicting the required torsion-free profile.
Positive primal loops are removed algebraically by contracting their
dual bridges in the signed bracket sum.

This proves the almost-alternating subclass of Shumakovitch's conjecture
with no genus, crossing-number, valence, or multiplicity bound. A
bounded primary literature search found no prior proof of the full
class. The complete mathematical proof and independent source review
are recorded below. Formalization and external academic acceptance
remain pending.
[Complete all-genus proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1402#issuecomment-7405349699)
[Earlier finite genus-four proof and review](https://github.com/the-omega-institute/trureturing-requests/issues/1402#issuecomment-7404980029)

[Independent GPT Pro review](https://github.com/the-omega-institute/trureturing-requests/issues/1402#issuecomment-7405498175)

## Order-two Khovanov torsion for every Turaev-genus-one knot

Every knot of Turaev genus one has a nonzero element of order exactly two
in ordinary even, unreduced, integral Khovanov homology. Dasbach–Lowrance
Theorem 3.5 supplies an A-adequate, B-adequate, or almost-alternating
diagram for the knot. Cheng Theorem 1.8 covers the adequate alternatives
and the all-genus result above covers the almost-alternating alternative.
The classification applies to non-split links and includes composite
knots. Together with adequacy of alternating knots this covers every
nontrivial knot of Turaev genus at most one. Lean formalization is pending.

[Proof and source references](https://github.com/the-omega-institute/trureturing-requests/issues/1402#issuecomment-7407060436)

## Proper rational replacements and crossing neighbors of $T(3,4)$

Every nontrivial knot of Turaev genus at most three related to
$T(3,4)$ or its mirror by one proper rational tangle replacement has
an element of order exactly two in ordinary even unreduced integral
Khovanov homology. The same conclusion holds throughout the
crossing-change neighborhood, with no genus restriction. The two
arguments use different gradings on the replacement maps.

The graded capacity estimate applies to a general replacement neighbor
$J$ of unreduced rational diagonal span at most four. The number of
cyclic $2$-primary factors for $K$ is at least

$$
\max\{0,(\det K-1-\dim_{\mathbb Q}Kh_{\mathrm{red}}(J;\mathbb Q)+\det J)/2\}.
$$

For $T(3,4)$, twelve graded profiles reduce to one formal candidate.
Its Rasmussen invariant and signature force Turaev genus at least
four. Its replacement maps cannot both have nonpositive quantum
degree, which excludes it for crossing changes.

[Proof and independent review](https://github.com/the-omega-institute/trureturing-requests/issues/1402#issuecomment-7408805111)
