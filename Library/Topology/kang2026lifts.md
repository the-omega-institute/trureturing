---
bibkey: kang2026lifts
authors: Z. Kang; T. Jäger
year: 2026
title: "On lifts of strictly ergodic subshifts by permutative sliding block codes"
doi: 10.48550/arXiv.2609.01140
url: https://arxiv.org/abs/2609.01140v1
claim: "Question 1.10 asks whether a minimal or strictly ergodic subshift admits a permutative code of length at least two with a minimal or strictly ergodic complete inverse image, optionally under a Toeplitz hypothesis."
strata_touched:
  - D5/S1/Dynamics/Symbolic/PermutativeLifts/UniversalRefutation
license: arXiv.org perpetual non-exclusive license
triage: anchor
---

# Permutative lifts and the general minimal branch

The source's Question 1.10 asks: given a minimal/strictly ergodic (Toeplitz)
subshift, does some permutative sliding block code of length at least two
have a minimal/strictly ergodic complete inverse image? Permutativity means
bijectivity in each endpoint with every other letter fixed. The same finite
alphabet is used for the source and image of the code. Theorem 1.3 describes
the entire lift as a finite permutation skew product with the actual prefix
fibre, of cardinality κ^(ℓ−1).

The linked formal construction addresses the general minimal branch without
the optional Toeplitz restriction. Its single infinite binary minimal base
has nonminimal entire lifts for all lengths and all such codes. It does not
claim the Toeplitz branch or a formal unique-ergodicity strengthening.

The coboundary mechanism is prior work, including Berthé, Goulet-Ouellet,
Nyberg-Brodda, Perrin and Petersen, arXiv:2403.17892v3, Definition 7.3,
Proposition 7.4 and Theorem 7.5. The candidate contribution is the explicit
recognizable factorial base simultaneously neutralizing all finite letter
actions. A bounded primary-source search on 2026-10-31 did not locate this
same uniform construction; it establishes neither worldwide absence nor
priority. Cited works announced as in preparation were unavailable.

## The revised theorem and continuous cocycles

Kang–Jäger prove in v2, Theorems 1.9(d) and 6.13, that a single
regular Toeplitz subshift has nonminimal entire lifts for every
permutative block code. Their Theorem 1.3 uses permutation
updates read from a single letter. The theorem of v2 resolves
the regular Toeplitz branch of the question posed in v1.
[Revised theorem](https://arxiv.org/html/2609.01140v2)

On the project's balanced regular Toeplitz subshift, every
continuous cocycle generator with values in a finite group has
a continuous transfer. A fixed finite window determines the
generator, and the two long common margins of the decoded
tiles make its full tile product independent of the neighbors.
The factorial repetition in a parent tile makes every full
parent product the identity, including for nonabelian groups.

Normalize the transfer at one base point. Minimality makes the
normalization unique, so transfers through finite quotients
pass to the inverse limit. Every open finite-to-one extension
therefore splits over this base, as do isometric skew products
with compact zero-dimensional metric fiber. For a compact
Hausdorff group, every generator has a transfer exactly when
the group is profinite. Equal tile offsets give proximal pairs,
so transfers of constant generators descend to the phase
odometer. A nontrivial identity component supplies a constant
generator whose power closure has a circle quotient.
[Complete proof and deferred Lean scope](https://github.com/the-omega-institute/trureturing-requests/issues/1223)

## Verified locator

DOI: 10.48550/arXiv.2609.01140.
Version URL: https://arxiv.org/abs/2609.01140v1.
Question: https://arxiv.org/html/2609.01140v1#S1.Thmdefinition10.
The retrieved version is dated 2026-09-01 and states the arXiv.org perpetual
non-exclusive license. This note cites mathematical statements and does not
redistribute the paper's text or code.

The same finite-window splitting also follows on the
Kang–Jäger v2 base from their printed construction. Its common
margins grow, and the cycle codes among their enumerated
permutative rules force the run exponents to be divisible by
each prescribed integer at sufficiently late stages. The
compatible phase and transfer arguments give the same profinite
conclusion there. Berthé et al. give the identity first-return
criterion for an individual cocycle.
[Kang–Jäger v2, Theorem 6.13 and equations (6.6)–(6.7)](https://arxiv.org/pdf/2609.01140v2)
· [Berthé et al., Corollary 7.11](https://arxiv.org/abs/2403.17892v3)

## Zero-dimensional distal extensions

Every distal extension of the balanced system with a compact
zero-dimensional total space is a product with an identity
system on its fiber. Distality here excludes distinct proximal
pairs in any fiber, and the total space can be nonminimal.

A finite clopen partition gives a relative symbolic factor.
Distality passes to that factor through idempotents in the
enveloping semigroup. If same-fiber names could agree on
arbitrarily long central blocks, shifting to their first
disagreement would give a distinct same-fiber pair agreeing
on a half-line. The resulting proximal pair is excluded.
One finite block therefore distinguishes all points of each
fiber. Closed cylinder images and minimality of the base
make the relative symbolic factor a finite covering.

Each covering splits by the continuous finite cocycle
theorem. Equivariance and minimality make the bonding maps
between the finite fibers constant along the base. Taking
their inverse limit gives the asserted product.
[Complete proof and deferred Lean scope](https://github.com/the-omega-institute/trureturing-requests/issues/1223#issuecomment-7339161343)

## Circle cohomology and compact monothetic skew products

For the balanced base, the cocycle \(y\mapsto\alpha y_0\) with values in
\(\mathbb R/\mathbb Z\) descends up to continuous cohomology to the phase
odometer exactly when \(\alpha\) is rational modulo \(1\). Every irrational
\(\alpha\) gives a strictly ergodic circle skew product. Same-phase points
carry opposing runs of level-\(n\) tiles. Subtracting their sums along any
prefix of the run forces successive nearest-integer approximations to an
angle to agree after rescaling by the factorial radix. The same argument
on runs of uniformly positive measure rules out measurable coboundaries
for any nonzero multiple of an irrational angle.

For a compact monothetic group \(K\) with dense generator \(g\), the
cocycle \(y\mapsto g^{y_0}\) descends exactly when \(K\) is profinite.
Its strictly ergodic minimal components are the fibers of the invariant
coordinate in \(K/K^0\) supplied by the transfer on that quotient.
The invariant probability measures correspond to the probabilities
on \(K/K^0\).

Every locally constant circle cocycle is continuously cohomologous to
\(\beta+\alpha y_0\). Its two full-tile sums determine \(\alpha\) and
\(\beta\), and the centered tile sums give the transfer. Its relative
class is \(\alpha\) modulo \(\mathbb Q\). Both the full relative cohomology
and its quotient by locally constant classes are rational vector spaces
of dimension continuum. For arbitrary continuous cocycles, descent
is equivalent to uniform convergence of the differences of sums on
equal-phase pairs up to their next level boundaries.

Downarowicz and Kasjan give the phase factor structure and measurable
isomorphism for regular Toeplitz systems. Glasner and Host construct
another regular Toeplitz base supporting minimal finite-group
extensions. The proofs here concern the specific balanced factorial
base and its continuous relative cohomology.
[Downarowicz–Kasjan, Theorems 2.1 and 2.5](https://doi.org/10.4064/sm8314-12-2015)
· [Glasner–Host, Theorem C.1](https://arxiv.org/abs/1111.0506)
· [Proof and deferred Lean scope](https://github.com/the-omega-institute/trureturing-requests/issues/1223#issuecomment-7340413177)
