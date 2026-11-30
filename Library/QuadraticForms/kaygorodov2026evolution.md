---
bibkey: kaygorodov2026evolution
authors: Ivan Kaygorodov; Cándido Martín González; Antonio Viruel
year: 2026
title: "Evolution algebras: a survey of results and a list of open problems"
doi: 10.48550/arXiv.2610.22248
url: https://arxiv.org/abs/2610.22248v1
claim: "Conjecture 4 asks for the simple complex evolution-algebra automorphism maximum max{n!, n(2^n-1)}; Theorem 4 and Conjecture 3 concern perfect algebra automorphisms; Question 46 asks whether dense square forces uniqueness of a Hilbert natural orthonormal basis; Question 14 asks whether an infinite natural-basis quotient can coexist with finite full automorphisms; Question 31 asks about realizing arbitrary linear algebraic groups as full evolution-algebra automorphism groups or group schemes; Question 12 asks whether intrinsic heredity is preserved by tensor products and direct sums; Conjecture 1 asks for perfect evolution algebras without nonzero idempotents over fields with a nontrivial finite separable odd-degree extension."
strata_touched:
  - D5/S3/QuadraticForms/EvolutionAlgebras/PrincipalNilGraph
  - D5/S3/QuadraticForms/EvolutionAlgebras/SimpleEvolutionAutomorphismMaximum
  - D5/S3/QuadraticForms/EvolutionAlgebras/FiniteAutomorphismsInfiniteNaturalBases
  - D5/S3/QuadraticForms/EvolutionAlgebras/HilbertNaturalBasisNonuniqueness
  - D5/S3/QuadraticForms/EvolutionAlgebras/EvolutionAutomorphismControl
  - D5/S3/QuadraticForms/EvolutionAlgebras/EvolutionBasisTransport
  - D5/S3/QuadraticForms/EvolutionAlgebras/NilpotencySpectrumRefutation
  - D5/S3/QuadraticForms/EvolutionAlgebras/EvolutionAutomorphismTangentBridge
  - D5/S3/QuadraticForms/EvolutionAlgebras/AlgebraicGroupRealizationRefutation
  - D5/S3/QuadraticForms/EvolutionAlgebras/DirectSumHeredityRefutation
  - D5/S3/QuadraticForms/EvolutionAlgebras/TensorProductHeredityRefutation
  - D5/S3/QuadraticForms/EvolutionAlgebras/DerivationRadicalQuotient
  - D5/S3/QuadraticForms/EvolutionAlgebras/CharTwoOddExtension
  - D5/S3/QuadraticForms/EvolutionAlgebras/FiniteFieldDistributionRefutation
  - D5/S3/QuadraticForms/EvolutionAlgebras/MaximalIdealReductionRefutation
license: citation-only
triage: anchor
---

# Evolution algebra automorphisms and ordinary nilpotency

Multiplication is bilinear and may be nonassociative. Theorem 4 supplies
monomiality for perfect evolution algebras. Section 2.1.6 describes the diagonal
arrow equations. Section 2.3, Conjecture 3 asks for the maximum automorphism
order over all perfect complex evolution algebras of each positive dimension,
including attainment, six specified small values and the factorial tail.
Monomiality and finite diagonal groups are credited supporting results, not a
solution of this conjecture. The quotient-control bound does not assert the
sharp maximum, attainment or an exclusive extremizer classification.

## Verified locator

- DOI: https://doi.org/10.48550/arXiv.2610.22248
- URL: https://arxiv.org/abs/2610.22248v1
- Text: https://arxiv.org/html/2610.22248v1
- Locations: Theorem 4; section 2.1.6 and Remark 19; section 2.3, Conjecture 3;
  Question 33 for the point-group sequence onto the permutation image and
  Question 42 for evolution-envelope existence, attainment, uniqueness and
  infinite-dimensional extension.
- Conjecture 2, §2.3, printed p. 27, finite-field distribution clause before
  the semicolon. Remark 23, printed p. 19, specifies uniform sampling of
  invertible structure matrices.

The group-scheme sequence in equation (2) has no terminal surjectivity claim
onto the full graph automorphism group. The formal model uses the actual image
and the actual block-action kernel.

## Hilbert natural-basis uniqueness

Section 2.2.8, Question 46, page 26 asks: "If the square of a Hilbert evolution algebra
is dense, is its natural orthonormal basis unique up to permutation and
unimodular scalars?" Section 1.8 and the cited Hilbert evolution algebra
framework allow real or complex scalars, complete orthonormal natural bases,
and continuous left multiplication. Here the square is the algebraic span of
all pair products and density is norm density. The subsequent sentence about
bounded derivations, automorphisms and spectral theory is a separate request.
A complex counterexample refutes the first universal assertion for the full
real-or-complex class. The first interrogative is a question in this source,
not a theorem attributed to its authors.

## Natural bases with finite full automorphisms

Section 2.2.2, Question 14 asks: "Describe the set of natural bases (up to
permutation and scaling) of a non-degenerate evolution algebra. When is it
finite? Can it be infinite for an algebra whose automorphism group is finite?"
The selected assertion is the entire final sentence. Section 1.1 permits
an arbitrary field, assumes finite dimension unless otherwise stated, and
identifies nondegeneracy with zero annihilator. Aut denotes all field-valued
linear multiplication automorphisms. Complex scalars give a permitted
existence witness. Basis equivalence allows arbitrary permutations and
independent nonzero scalars, without quotienting by algebra automorphisms.

The two-dimensional algebra and its finite full group are prior ingredients
from arXiv:1807.02362v1 and arXiv:2303.00862v1. The Q14 endpoint combines
these with a separated infinite family in the exact basis quotient. It
does not answer the first two interrogatives or assert global priority.

## Ordinary nilpotency spectrum

Section 1.1 defines ordinary lower powers by A^1=A and
A^m=sum_{i=1}^{m-1} A^i A^{m-i}. The products are bilinear and need not
be associative or power-associative. Section 2.3, Conjecture 9 states that
over each infinite field an n-dimensional nilpotent evolution algebra of
index k+1 exists exactly when k=2^a for 0<=a<=n-1, or k has at least two
nonzero binary digits and floor(log_2 k)+s_2(k)<=n-1. A natural basis
requires zero mixed products; zero natural squares are allowed.

The fifteen-dimensional rational algebra in
`D5/S3/QuadraticForms/EvolutionAlgebras/NilpotencySpectrumRefutation`
has ordinary index 256. At k=255, the logarithm and binary digit count
are 7 and 8, whose sum exceeds 15-1. The construction and its proof
are project results, while the question and definitions are from this survey.

## Simple-algebra automorphism maximum

Conjecture 4, section 2.3, page 28 states: “Over ℂ, the maximal order of the
automorphism group of a simple n-dimensional evolution algebra is
max{n!, n(2ⁿ−1)}.” The dimension is positive. The same paragraph identifies the
cyclic product and generic complete-support products as attaining families.

The source's Theorem 6 uses simplicity in the usual ideal sense. Its cited
Cabrera Casado, Siles Molina and Velasco source, arXiv:1601.01832v2, section 4, page 18,
states: “We recall that an algebra A is simple if A² ≠ 0 and 0 is the only
proper ideal.” The formal predicate quantifies over every complex vector
subspace absorbing multiplication on both sides. The full group consists of
all complex linear multiplication automorphisms, without an associativity
or multiplicative-unit assumption.

The uniform maximum proof and the explicit I+J attaining family are
repository results. Strong connectivity makes the successor quotient one
cycle. A supported permutation gives equal positive quotient fibers. The
joint group bound reduces to h(2ʰ−1)(k!)ʰ with n=hk; the factorial comparison
and its boundary cases give the asserted maximum. Classification of all
extremizers and attainment over other fields remain open here.

## Algebraic-group realization

Question 31 (Realisation of algebraic groups), section 2.2.5, page 24:
“Let G be a linear algebraic group over 𝕜. Is there a finite-dimensional evolution
𝕜-algebra A with Aut(A) ≅ G(𝕜) as abstract groups? with Aut(A) ≅ G as
algebraic groups? with 𝐀𝐮𝐭(A) ≅ G as group schemes?”

The second and third interrogatives are the selected assertions. Over Complex,
they are encoded by polynomial-closed subgroups of Matrix.GeneralLinearGroup
and natural equivalences with all multiplication-preserving linear automorphisms
after extension to every commutative unital coefficient algebra. This includes
coefficient algebras with nilpotents. Finite-dimensional algebras are represented
on Fin d → Complex, with an existential natural basis and no nondegeneracy or
perfectness assumption. The SL3 obstruction is a repository-derived consequence
of the semisimple derivation classification and the tangent construction.
The full SLn family and the abstract-group question are not formalized here.
The literature screen recorded in issue #21840 is partial; exhaustive priority
and journal/preprint equivalence remain ASSUMED-UNVERIFIED.

## Question 12: intrinsic heredity and direct sums

Section 2.2.2, Question 12 (Hereditary evolution algebras), p. 22 asks:

> Characterise the evolution algebras all of whose subalgebras are evolution algebras. Is this property detected by the graphs? Is it preserved by tensor products and direct sums? What about ideals?

Here heredity requires every multiplication-closed linear subspace to admit
its own natural basis; that basis need not extend to one of the ambient algebra.
The source permits arbitrary fields and assumes finite dimension unless stated
otherwise.

The refutation of the affirmative direct-sum assertion in
`D5/S3/QuadraticForms/EvolutionAlgebras/DirectSumHeredityRefutation`
is repository-derived. It uses rational hereditary factors of dimensions four
and three whose direct sum contains a subalgebra with no intrinsic natural basis.
The characterization, graph-detection, tensor-product and ideal clauses remain
open in this result.

## Question 12: tensor products

The tensor-product clause in [Question 12](https://arxiv.org/html/2610.22248v1#Thmquestion12)
is formalized in `D5/S3/QuadraticForms/EvolutionAlgebras/TensorProductHeredityRefutation`.
The two factors are the same two-dimensional hereditary algebra over the
field with two elements. Their algebraic tensor product contains a
multiplication-closed subspace in which all squares vanish and one mixed
product is nonzero. Such a subspace admits no natural basis.

## Maximal-ideal reductions

Section 2.2.1, Question 4 asks, “Do the reductions $E/\mathfrak m E$ at
maximal ideals determine $E$?” The survey credits the question to Dolores
Martín Barquero and Cándido Martín González and points to its reference
[16] for rank two over domains. Theorem 1(2) of that reference already
yields a negative answer over $\mathbb Z_{(3)}$ using parameters 1 and 4.
The formal result treats the finite free perfect rank-two reconstruction
assertion by constructing a witness over the finite local dual numbers
over $\mathbb F_3$. [Question 4](https://arxiv.org/html/2610.22248v1#Thmquestion4) · [Domain classification](cabrera2022domains.md)

## Zero-annihilator derivations and simple ideals

Corollary 8 of the supplied released v2 note, *A negative answer to Question 31:
special linear obstructions for evolution algebras* (3 November 2026), by
Haobo Ma, then Wenlin Zhang, gives the zero-annihilator radical-quotient and
simple-ideal consequences. This note is a distinct source from the survey
above; its byline and attribution are preserved, without a priority claim.

`DerivationRadicalQuotient.result` treats every finite-dimensional actual
evolution algebra over every algebraically closed characteristic-zero field
with zero annihilator. Its actual derivation Lie algebra modulo its actual
solvable radical is Lie equivalent to a finite direct sum of standard
orthogonal algebras of sizes at least three. The empty sum is permitted.
No semisimplicity, perfectness, unit, associativity or square-dimension
condition is assumed. The old semisimple block theorem retains its original
hypothesis.

The companion `simple_ideal_type` proves that every actual nonabelian simple
ideal has type so3 or so_m with m at least five. The classical size-four
orthogonal algebra is explicitly split into two size-three algebras.
`simple_ideal_not_sl3` and `simple_ideal_not_g2` exclude actual sl3 and mathlib's
actual Serre-presentation G2, respectively. For G2, the proof constructs a
surjection to a proved fourteen-dimensional matrix image; a hypothetical
simple-ideal equivalence supplies simplicity and makes that map an actual
Lie equivalence. An unconditional Serre normal-form or dimension theorem is
not claimed. These exclusions concern ideals, not arbitrary subalgebras or
faithful actions.

The proof reuses the canonical derivation equations, natural-basis
normalization, and pointwise-stabilizer quotient maps. Solvable extensions,
orthogonal simplicity and dimensions, the size-four splitting, and the G2
representation are classical ingredients. The higher special-linear family,
orthogonal full-functor realizations, distinction examples and Cartier
smoothness remain outside this K2 formalization.

## Perfect evolution algebras from odd-degree extensions

[Conjecture 1](https://arxiv.org/html/2610.22248v1#Thmconjecture1) states:
“If 𝕜 has a finite separable extension of odd degree greater than 1, then for
some n there is a perfect n-dimensional evolution 𝕜-algebra without non-zero
idempotents.” [Theorem 18(2)](https://arxiv.org/html/2610.22248v1#Thmtheorem18)
constructs a two-dimensional example given a cubic extension.

The characteristic-two case uses every finite separable extension of odd
degree d greater than one and produces dimension d minus one. The trace
kernel identifies the quotient by the ground field in the construction of
Lyubich and Tsukerman. Assigning zero mixed products to a basis gives an
evolution product with the same square map, and separability makes the basis
squares span the trace kernel. See [Lyubich and Tsukerman](lyubichtsukerman2014idempotents.md).

## Question 15: principal nilness and nilpotence

Section 2.2.2, Question 15, printed p. 22 asks for a combinatorial
characterisation of nil evolution algebras of arbitrary dimension in terms
of their natural-basis graph, and whether finitely generated evolution
algebras of bounded principal nil index are necessarily nilpotent.

The algebraic category uses a Hamel natural basis over an arbitrary field.
Section 1.1 (p. 3) defines the directed graph by nonzero square coordinates
and ordinary lower powers by every positive split. Section 1.5 specifies
the principal powers by successive right multiplication. The complete
graph characterisation and the uniform implication are the subject of
[preregistration #36177](https://github.com/the-omega-institute/trureturing/issues/36177).

The finite-dimensional shortest-cycle argument is due to Elduque and Labra,
Theorem 3.4 ([arXiv:1312.4685v1](https://arxiv.org/abs/1312.4685v1)).
Tian and Zou, Definitions 2.1–2.2 and Theorem 2.3, distinguish right powers
from all-bracketing products and relate right nilpotence to products of
structure coefficients along walks ([arXiv:1404.5523v1](https://arxiv.org/abs/1404.5523v1)).
Ouattara and Savadogo, Lemma 2.3, use unique increasing index order in the
finite triangular setting ([DOI:10.56947/gjom.v8i1.299](https://doi.org/10.56947/gjom.v8i1.299)).
The Hilbert completion in Cadavid, Rodríguez and Vidal allows vectors of
infinite support and is a different category.
