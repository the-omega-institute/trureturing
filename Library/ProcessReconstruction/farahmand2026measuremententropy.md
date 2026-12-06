---
bibkey: farahmand2026measuremententropy
authors: Zahra Farahmand, Nicola Togni, Anna Dawid, and Juan Carrasquilla
year: 2026
title: "Compressibility of randomized quantum measurement records reveals entanglement and criticality"
doi: 10.48550/arXiv.2612.06300
url: https://arxiv.org/abs/2612.06300v1
claim: "Section II.1 defines randomized Pauli measurement entropy. Section VI asks for a correction that isolates quantum correlations in mixed states."
strata_touched:
  - D5/S3/Quantum/Tomography/InformationalCompletenessEquivalence
license: citation-only
triage: anchor
---

# Entanglement from the entropies of calibrated local readouts

The source's randomized measurement entropy adds the entropy of the
setting choice to an average of the outcome entropies. Retaining the
entropy separately at each labeled setting gives a stronger record.
For a two-qubit state with maximally mixed marginals and real Pauli
correlation matrix T, the probability of outcome signs x and y at
unit axes u and v is (1+xy uᵀTv)/4. Strict monotonicity of binary
entropy therefore identifies the per-setting entropy with |uᵀTv|.
[Farahmand et al., §II.1 and §VI](https://arxiv.org/html/2612.06300v1)

For the nine Cartesian settings, the recorded entropies and even
the global purity can agree across a separable and an entangled
state. The earlier analysis gives a sharp maximum of 1/6 for the
negativity of a state sharing such an entropy profile with a
separable state. It also gives exact setting counts with Cartesian
inputs. [Pauli entropy obstruction and Cartesian setting counts](https://github.com/the-omega-institute/trureturing-requests/issues/1463)

## Exact criterion for the input axes

Assume the output axes have the real complement property. For any
partition of the output axes, at least one part must span ℝ³. Five
axes with every triple independent meet the condition. If two
correlation matrices match the entropy data, each input axis u
then satisfies T′ᵀu = ±Tᵀu. If T is invertible and the input axes
span, the map (Tᵀ)⁻¹T′ᵀ is a linear involution. A common sign
preserves the singular values. For mixed signs, the two
eigenspaces give a line and a complementary plane covering the
input axes. If those eigenspaces are orthogonal, the singular
values still agree. If both candidate matrices have deficient
rank, both physical states are separable.
[Real complement property](https://arxiv.org/abs/math/0412411)

The entropy grid identifies negativity, or just separability, for
every state in this class exactly when the input axes span and no
nonorthogonal line and complementary plane cover the input set.
The same criterion applies if global purity is supplied. A
deficient measured span leaves a state pair with equal purity
and opposite entanglement. For a nonorthogonal covering, the
reflection R fixing one subspace and negating the other has
singular values s, 1 and 1/s with s > 1. Take a correlation
matrix T and its reflected matrix RᵀT. Choose T with a row Gram that has diagonal (1,1,s²) in the
right singular basis of Rᵀ, with both the 12 and 21 entries h
in (0,1) and all other off-diagonal entries zero. The reflected Gram has diagonal
(s²,1,1) and off-diagonal entries sh at the same positions.
The Gram traces agree. With q=√(1−h²), the respective nuclear
norms are s+√(2+2q) and 1+√(s²+1+2sq). The first is strictly
larger for 0<q<1.
A common positive scaling then gives two positive definite
states on opposite sides of the separability threshold, with
the same purity and matching entropies at every output axis.
[Proof, exact example and Lean target](https://github.com/the-omega-institute/trureturing-requests/issues/1463#issuecomment-7461612849)

## Minimal rectangular setting count

With three input axes, the criterion requires them to be
mutually orthogonal. With an orthonormal input triple, a
failure of output phase retrieval creates a row ambiguity.
Two common additional rows make the two nuclear norms differ
while the larger-norm matrix has full rank. Orienting and
scaling the matrices makes the ambiguity cross the physical
separability threshold. Hence every fixed rectangular grid
with fewer than 15 pairs fails without separately supplied
purity. Three orthonormal inputs and five full-spark outputs
attain the count. The minimum over nonrectangular menus
remains open. [Rectangular lower bound](https://github.com/the-omega-institute/trureturing-requests/issues/1463#issuecomment-7461612849)

The normalized Choi states of unital trace-preserving qubit
channels have maximally mixed marginals. The same observation
is implemented by preparing a uniform sign in the transposed
input basis and recording the output sign. Choi separability
then identifies the entanglement-breaking property. The result
concerns the fixed observation map and its state and process
fibers. [Entanglement-breaking channels](https://arxiv.org/abs/quant-ph/0302031)

## Four-by-four grids leave an entanglement ambiguity

Every complete entropy grid with at most four axes on each side
admits a separable and an entangled state with identical records.
For two full-spark four-axis sets, rescale the calibrated rows by
their null vectors to express the correlations as a four-by-four
matrix with zero row and column sums. For a four-cycle permutation
matrix P the patterns I−P and P²−P³ have disjoint support. Their
sum and difference with matching coefficient magnitudes therefore
give equal observations. Averaging the two cycle orientations
finds a strict nuclear-norm separation in arbitrary input and
output metrics. A perturbation gives full rank and allows a common
physical scaling across the separability threshold. On the regular
tetrahedral grid there is an explicit pair with common purity 7/20
and entangled negativity (3√2−4)/20.
[Proof and exact example](https://github.com/the-omega-institute/trureturing-requests/issues/1463#issuecomment-7461977141)

## Arbitrary lists and generic axis choices

Without separately supplied purity, every fixed list of twelve
or fewer product settings has a separable and an entangled state
with identical per-setting entropies. In a spanning list, select
four independent rank-one forms with a triple whose input axes and
output axes each span three dimensions. The invertible matrices
in their joint kernel realize an open set of orthogonal polar
factors. The proof bounds the exceptional factors by an incidence
calculation with equal-singular-value rank-two matrices in the
four-dimensional measurement span. The remaining eight or fewer
forms have a common kernel direction with nonzero nuclear-norm
derivative at one of those invertible matrices. Opposite
perturbations in that direction give the physical separability
collision after common scaling. The unrestricted minimum lies
between 13 and 15. [Polar-factor lemma and exact example](https://github.com/the-omega-institute/trureturing-requests/issues/1463#issuecomment-7462907117)

For the entropy-only problem, any successful list with 13 settings
must repeat an axis ray on one site. If both sites have pairwise
distinct rays, a successful 14-setting design would have to include
a dependent nine-set of product sensing matrices while every ten-set
spans the real three-by-three matrix space. The proof combines a
two-row polar-factor lemma with the classification of singular
four- and five-form kernels for distinct rays.

Every successful list of at most 14 settings must have at least
seven entries outside each plane on either site. A rank-one direction
detected by very few settings forces those settings to span a whole
row or column sensing space. A two-row ambiguity completed by a
common third row rules out the cases with only five or six entries
outside a plane.
[Proofs and Lean targets](https://github.com/the-omega-institute/trureturing-requests/issues/1463#issuecomment-7463856141)

When a block of product settings matches the local axis rays by one
invertible projective map and has sensing rank at most five, the
orthogonal polar factors of invertible matrices in its kernel span
the full real 3-by-3 matrix space. The two limits around a rank-two
kernel matrix give opposite orthogonal completions of its partial
polar factor. A successful entropy-only list must therefore have a
spanning complement to every such block. In particular, six matched
settings of rank at most five rule out a 14-setting list.
[Proof and Lean target](https://github.com/the-omega-institute/trureturing-requests/issues/1463#issuecomment-7463955207)

Suppose every triple of local axis rays is linearly independent at
each site. A successful fourteen-setting entropy-only list must
contain at least 24 linearly dependent nine-subsets of its sensing
matrices. Every such list has an independent eight-subset with an
invertible matrix in its kernel, and its six-setting complement is
projectively matched. If one of the eight also obeys that
correspondence, the determinant cubic forces a complete quadrilateral
in the restricted measurement lines and gives at least 42 dependent
nine-subsets.
[Proof, exact cubic example and Lean targets](https://github.com/the-omega-institute/trureturing-requests/issues/1463#issuecomment-7464384209)

For an open dense set of lists with sixteen settings, the first
eight forms have an invertible correlation kernel matrix Y. The
remaining forms generically do not span its orthogonal polar
factor. A matrix X in their kernel then gives identical
magnitudes for Y+tX and Y−tX but unequal nuclear norms for small
nonzero t. Common scaling gives physical states of opposite
separability. With seventeen generic settings the full-spark
condition recovers T up to sign.

Supplying global purity changes the generic threshold to sixteen.
With fifteen generic settings the perturbation direction X can
also be taken Frobenius-orthogonal to Y, which gives equal purity
and preserves the nuclear-norm separation. With sixteen generic
settings every split into two groups of eight has nonorthogonal
kernel lines. Equal purity rules out a nontrivial sign split.
These thresholds concern exact per-setting entropies of states
with maximally mixed marginals.
[Proofs and Lean targets](https://github.com/the-omega-institute/trureturing-requests/issues/1463#issuecomment-7462743805)
