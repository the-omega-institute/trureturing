# The semilinear group and its two centralizer orders

## Abstract

The semilinear group and its Jordan and Singer centralizers.

**Definition 1.1 (Characteristic two).**

$$\operatorname{Fact}(\operatorname{Prime}(2))$$

*Formalization.* `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.field64Prime` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The primality instance supplies the proof that 2 is prime.

**Definition 1.2 (The field of order 64).**

$$\operatorname{Field64}=\operatorname{GaloisField}(2,6)$$

*Formalization.* `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.Field64` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The field is GaloisField at prime 2 and exponent 6.

**Definition 1.3 (The linear group).**

$$\operatorname{Linear}=\operatorname{GL}(\operatorname{Fin}(3),\operatorname{Field64})$$

*Formalization.* `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.Linear` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The linear group consists of invertible matrices indexed by Fin 3 over Field64.

**Definition 1.4 (The projective linear group).**

$$\operatorname{Projective}=\operatorname{PGL}(3,\operatorname{Field64})$$

*Formalization.* `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.Projective` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The projective linear group is PGL of degree 3 over Field64.

**Definition 1.5 (The projective special linear group).**

$$\operatorname{PSL}=\operatorname{ProjectiveSpecialLinearGroup}(\operatorname{Fin}(3),\operatorname{Field64})$$

*Formalization.* `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.PSL` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The projective special linear group is the determinant-one group on Fin 3 over Field64 modulo its centre.

**Definition 1.6 (Finiteness of the projective group).**

$$\operatorname{Finite}(\operatorname{Projective})$$

*Formalization.* `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.projectiveFinite` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The finite linear group maps surjectively onto its projective quotient.

**Definition 1.7 (Fourth Frobenius).**

$$\operatorname{sigma}=\operatorname{Frobenius}(\operatorname{ZMod}(2),\operatorname{Field64})^2$$

*Formalization.* `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.sigma` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The field automorphism is the square of the characteristic Frobenius over the prime field.

**Theorem 1.8 (Action of the fourth Frobenius).**

$$\forall\operatorname{x}:\operatorname{Field64},\operatorname{sigma}(\operatorname{x})=\operatorname{x}^4$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.sigma_apply` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each field element x is sent to its fourth power.

**Definition 1.9 (The field automorphism factor).**

$$\operatorname{FieldFactor}=\operatorname{zpowers}(\operatorname{sigma})$$

*Formalization.* `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.FieldFactor` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The right factor is the subgroup of powers of sigma.

**Theorem 1.10 (Order of the fourth Frobenius).**

$$\operatorname{card}(\operatorname{FieldFactor})=3$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.card_fieldFactor` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The field automorphism factor has cardinality 3.

**Definition 1.11 (Finiteness of the field factor).**

$$\operatorname{Finite}(\operatorname{FieldFactor})$$

*Formalization.* `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.fieldFactorFinite` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The order-three field factor is finite.

**Definition 1.12 (Projective Frobenius action).**

$$\operatorname{fieldAction}=\operatorname{pglAction}(\operatorname{Fin}(3),\operatorname{Field64})\circ\operatorname{toRingEquiv}\circ\operatorname{subtype}(\operatorname{zpowers}(\operatorname{sigma}))$$

*Formalization.* `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.fieldAction` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The action sends a power of sigma to its induced entrywise automorphism of the projective quotient.

**Definition 1.13 (The semilinear group).**

$$\operatorname{Candidate}=\operatorname{SemidirectProduct}(\operatorname{Projective},\operatorname{FieldFactor},\operatorname{fieldAction})$$

*Formalization.* `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.Candidate` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This is the semidirect product of the projective linear group by the field factor using fieldAction.

**Definition 1.14 (Finiteness of the semilinear group).**

$$\operatorname{Finite}(\operatorname{Candidate})$$

*Formalization.* `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.candidateFinite` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The semidirect product has the product of its two factors as its underlying type.

**Definition 1.15 (Embedding of PSL).**

$$\operatorname{pslEmbedding}=\operatorname{inl}\circ\operatorname{toPGL}$$

*Formalization.* `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.pslEmbedding` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Embed the projective special linear group into the projective linear group and then into the left factor of the semidirect product.

**Theorem 1.16 (Injectivity of the PSL embedding).**

$$\operatorname{Injective}(\operatorname{pslEmbedding})$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.pslEmbedding_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Both the projective special linear embedding and the left-factor inclusion are injective.

**Definition 1.17 (The embedded projective special linear group).**

$$\operatorname{pslImage}=\operatorname{range}(\operatorname{pslEmbedding})$$

*Formalization.* `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.pslImage` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This subgroup is the range of pslEmbedding.

**Theorem 1.18 (Order of the semilinear group).**

$$\operatorname{card}(\operatorname{Candidate})=844215551262720$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.card_candidate` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The order of the semilinear group is 844215551262720.

**Definition 1.19 (The Jordan element).**

$$\operatorname{jordan}=\operatorname{GLOfMatrix}(((1,1,0),(0,1,1),(0,0,1)))$$

*Formalization.* `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.jordan` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The upper-triangular matrix has diagonal entries 1, entries 1 immediately above the diagonal, and all other entries 0. Its entries lie in the prime field.

**Definition 1.20 (The regular unipotent class).**

$$\operatorname{jordanProjective}=\operatorname{mk}(\operatorname{jordan})$$

*Formalization.* `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.jordanProjective` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

This is the projective image of the Jordan element.

**Theorem 1.21 (The Jordan centralizer order).**

$$\operatorname{card}(\operatorname{centralizer}(\operatorname{Candidate},\operatorname{inl}(\operatorname{jordanProjective})))=12288$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.card_centralizer_jordan_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The ambient centralizer of the regular unipotent class has 12288 elements. The linear commutant is the invertible part of the algebra of polynomials in the Jordan block, and the field factor fixes the block.

**Definition 1.22 (Divisibility in the left factor).**

$$\operatorname{BaseCentralizersDivisible}\iff(\forall\operatorname{x}:\operatorname{Projective},3\mid\operatorname{card}(\operatorname{centralizer}(\operatorname{Candidate},\operatorname{inl}(\operatorname{x}))))$$

*Formalization.* `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.BaseCentralizersDivisible` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For each x in the projective linear group, 3 divides the order of its centralizer in the semilinear group after left-factor inclusion.

**Theorem 1.23 (Reduction for left-factor centralizers).**

Lean statement: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.base_centralizers_divisible_of_cases`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.base_centralizers_divisible_of_cases` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

If every projective element either has projective centralizer order divisible by 3 or is conjugate to the Jordan class, every left-factor element has ambient centralizer order divisible by 3.

**Theorem 1.24 (Divisibility in the semilinear group).**

$$\operatorname{BaseCentralizersDivisible}\implies(\forall\operatorname{x}:\operatorname{Candidate},3\mid\operatorname{card}(\operatorname{centralizer}(\operatorname{Candidate},\operatorname{x})))$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.all_centralizers_divisible_of_base` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Divisibility for the left factor extends to the whole group because all other elements have order-three image in the field factor.

**Theorem 1.25 (Failure of the conjectured alternatives).**

Lean statement: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.not_conjecture_alternative_of_base`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.not_conjecture_alternative_of_base` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Divisibility in the left factor entails failure of the disjunction by giving an odd quasi-central prime in the whole group.

**Definition 1.26 (The action on the simple subgroup).**

$$\operatorname{AlmostSimpleWithPSL}\iff(\operatorname{IsSimpleGroup}(\operatorname{pslImage})\land\neg\operatorname{IsMulCommutative}(\operatorname{pslImage})\land(\exists\operatorname{f}:\operatorname{MonoidHom}(\operatorname{Candidate},\operatorname{Aut}(\operatorname{pslImage})),\operatorname{Injective}(\operatorname{f})\land\operatorname{f}\circ\operatorname{subtype}(\operatorname{pslImage})=\operatorname{conj}))$$

*Formalization.* `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.AlmostSimpleWithPSL` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The image of PSL is simple and noncommutative and admits an injective ambient conjugation action whose restriction to the subgroup is inner conjugation.

**Definition 1.27 (The Singer element).**

$$\operatorname{singer}=\operatorname{inl}(\operatorname{mk}(\operatorname{MatrixOfLeftMultiplication}(\operatorname{alpha})))$$

*Formalization.* `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.singer` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Choose a generator alpha of the cubic extension unit group and write its multiplication matrix in its power basis. Take its projective image and include it in the left factor.

**Theorem 1.28 (The Singer centralizer order).**

$$\operatorname{card}(\operatorname{centralizer}(\operatorname{Candidate},\operatorname{singer}))=4161$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.card_centralizer_singer_exact` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The Singer element has ambient centralizer order 4161. A twisted conjugacy reduces to 64 raised to the cubic Frobenius index times 4 raised to the field twist index being congruent to 1 modulo 4161. Each index ranges from 0 to 2, and the nine residues give 1 only when both indices are 0. The field twist and the scalar are then both trivial.

**Theorem 1.29 (Exact centralizer invariants).**

$$\operatorname{BaseCentralizersDivisible}\implies(\operatorname{centralizerGcd}(\operatorname{Candidate})=3\land\operatorname{classSizeLcm}(\operatorname{Candidate})=281405183754240\land(\forall\operatorname{p}:\mathbb{N},\operatorname{QuasiCentralPrime}(\operatorname{Candidate},\operatorname{p})\iff\operatorname{p}=3))$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.exact_invariants_of_base` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Under divisibility in the left factor, the centralizer gcd is 3, the class size lcm is 281405183754240, and the quasi-central primes are exactly the singleton containing 3.

## References

- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.AlmostSimpleWithPSL`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.BaseCentralizersDivisible`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.Candidate`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.Field64`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.FieldFactor`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.Linear`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.PSL`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.Projective`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.all_centralizers_divisible_of_base`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.base_centralizers_divisible_of_cases`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.candidateFinite`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.card_candidate`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.card_centralizer_jordan_exact`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.card_centralizer_singer_exact`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.card_fieldFactor`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.exact_invariants_of_base`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.field64Prime`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.fieldAction`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.fieldFactorFinite`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.jordan`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.jordanProjective`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.not_conjecture_alternative_of_base`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.projectiveFinite`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.pslEmbedding`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.pslEmbedding_injective`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.pslImage`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.sigma`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.sigma_apply`
- Truth anchor: `D5/S3/FiniteGroups/CaminaFullIndex/CaminaCandidate.singer`
- Dependency: [D5/S3/FiniteGroups/CaminaFullIndex/CaminaFullIndex](CaminaFullIndex.md)
- Dependency: [D5/S3/FiniteGroups/CaminaFullIndex/CaminaProjective](CaminaProjective.md)
