# Entropy conditioning and Pascal summation

## Abstract

Conditional product laws and the minimum recurrence supply the finite proof.

On each conditioning block, the smaller of the two nonnegative remainder expressions obeys a two-child estimate. Summation with Pascal weights cancels the intermediate layers. A conditionally independent product supplies the entropy identities against which the estimate is evaluated.

**Definition 1.1 (Entropy coordinates).**

Lean statement: `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.Profile`

*Formalization.* `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.Profile` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The profile assigns one real value to every finite block of labels.

**Definition 1.2 (Conditional mutual information in coordinates).**

Lean statement: `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.cmi`

*Formalization.* `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.cmi` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Subtract the entropy of the conditioning block and the entropy of the full union from the two conditional marginal terms.

**Definition 1.3 (Shannon nonnegativity).**

Lean statement: `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.Shannon`

*Formalization.* `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.Shannon` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Every triple of blocks has nonnegative conditional mutual information. The blocks may intersect.

**Definition 1.4 (The two conditional defects).**

Lean statement: `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.defect`

*Formalization.* `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.defect` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The defect of Z adds the information between X and Z given Y and the information between Y and Z given X, both in the ambient conditioning block.

**Definition 1.5 (The complementary remainder).**

Lean statement: `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.remainder`

*Formalization.* `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.remainder` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The sum adds the two CMI terms with enlarged contexts and the CMI of the auxiliary pair.

**Definition 1.6 (The Ingleton expression).**

Lean statement: `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.ingleton`

*Formalization.* `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.ingleton` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The score is the complementary remainder minus the CMI of the primary pair.

**Definition 1.7 (The minimum remainder).**

Lean statement: `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.minimum`

*Formalization.* `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.minimum` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The smaller of the primary CMI and the complementary remainder gives a nonnegative boundary value under the Shannon conditions.

**Theorem 1.8 (Symmetry of the conditional mutual information).**

Lean statement: `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.cmi_comm`

*Proof.* Machine-checked in Lean as `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.cmi_comm` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Interchanging the first two blocks preserves the four terms.

**Theorem 1.9 (Conditional mutual information chain rule).**

Lean statement: `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.cmi_chain`

*Proof.* Machine-checked in Lean as `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.cmi_chain` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Split the union in the second block and adjoin its first part to the conditioning set for the second summand.

**Theorem 1.10 (The defect of a conditionally independent union).**

Lean statement: `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.defect_union_le`

*Proof.* Machine-checked in Lean as `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.defect_union_le` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A vanishing CMI of the two blocks given the primary pair lets the chain rule bound the union defect by the sum.

**Theorem 1.11 (The journal row from indexed conditioning blocks).**

Lean statement: `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.journal_four_of_conditioning_blocks`

*Proof.* Machine-checked in Lean as `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.journal_four_of_conditioning_blocks` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The root equality, child transports, four vanishing CMIs and prefix defect bound give the binomially weighted recurrence. The nonnegative boundary gives the journal inequality.

**Definition 1.12 (Entropy of finite marginals).**

Lean statement: `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.finiteProfile`

*Formalization.* `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.finiteProfile` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Restrict the family of readouts to the indicated block, take its finite pushforward law and apply Shannon entropy.

**Theorem 1.13 (Composition of finite pushforwards).**

Lean statement: `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.pushforward_comp`

*Proof.* Machine-checked in Lean as `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.pushforward_comp` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Sum over the fibers of the intermediate map and use fiberwise summation for the composite map.

**Theorem 1.14 (The empty marginal).**

Lean statement: `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.finiteProfile_empty`

*Proof.* Machine-checked in Lean as `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.finiteProfile_empty` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The empty product has one point. Its mass is one, so its entropy is zero.

**Theorem 1.15 (Shannon nonnegativity of a finite law).**

Lean statement: `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.finiteProfile_shannon`

*Proof.* Machine-checked in Lean as `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.finiteProfile_shannon` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The block CMI agrees with the existing finite conditional mutual information and inherits its nonnegativity.

**Definition 1.16 (A finite conditional product).**

Lean statement: `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.productLaw`

*Formalization.* `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.productLaw` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Multiply the base mass by the product of the factor masses on that base fiber.

**Theorem 1.17 (Normalization of the conditional product).**

Lean statement: `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.productLaw_is_law`

*Proof.* Machine-checked in Lean as `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.productLaw_is_law` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each factor sums to one on every positive-mass base fiber. Fibers of base mass zero contribute zero.

**Theorem 1.18 (A factor marginal of the conditional product).**

Lean statement: `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.pushforward_productLaw_pair`

*Proof.* Machine-checked in Lean as `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.pushforward_productLaw_pair` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Retain the base and a selected factor, and sum all other factors out.

**Theorem 1.19 (Transport by a mass-preserving permutation).**

Lean statement: `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.pushforward_congr_of_preserving`

*Proof.* Machine-checked in Lean as `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.pushforward_congr_of_preserving` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A sample permutation that preserves masses transports a readout without changing its pushforward law.

**Theorem 1.20 (Entropy under injective relabeling).**

Lean statement: `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.entropy_pushforward_injective`

*Proof.* Machine-checked in Lean as `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.entropy_pushforward_injective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The image law is the original readout law extended by zero along the injection, preserving entropy.

**Theorem 1.21 (Entropy transport on blocks of labels).**

Lean statement: `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.finiteProfile_image`

*Proof.* Machine-checked in Lean as `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.finiteProfile_image` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Reindexing retained coordinates along an injection gives the same entropy as selecting their image block.

**Definition 1.22 (Projection of a factor pair).**

Lean statement: `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.readPair`

*Formalization.* `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.readPair` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The Boolean selector chooses the first or second component.

**Definition 1.23 (Coordinates of a conditional product).**

Lean statement: `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.productReadout`

*Formalization.* `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.productReadout` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A coordinate with no factor owner reads the base. A coordinate with a factor owner reads that pair.

**Theorem 1.24 (Independence of disjoint factor readouts).**

Lean statement: `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.cmi_productReadout_eq_zero`

*Proof.* Machine-checked in Lean as `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.cmi_productReadout_eq_zero` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The two blocks use disjoint nonbase factors. Their joint conditional law factorizes over the base readout.

## References

- Truth anchor: `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.Profile`
- Truth anchor: `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.Shannon`
- Truth anchor: `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.cmi`
- Truth anchor: `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.cmi_chain`
- Truth anchor: `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.cmi_comm`
- Truth anchor: `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.cmi_productReadout_eq_zero`
- Truth anchor: `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.defect`
- Truth anchor: `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.defect_union_le`
- Truth anchor: `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.entropy_pushforward_injective`
- Truth anchor: `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.finiteProfile`
- Truth anchor: `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.finiteProfile_empty`
- Truth anchor: `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.finiteProfile_image`
- Truth anchor: `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.finiteProfile_shannon`
- Truth anchor: `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.ingleton`
- Truth anchor: `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.journal_four_of_conditioning_blocks`
- Truth anchor: `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.minimum`
- Truth anchor: `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.productLaw`
- Truth anchor: `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.productLaw_is_law`
- Truth anchor: `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.productReadout`
- Truth anchor: `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.pushforward_comp`
- Truth anchor: `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.pushforward_congr_of_preserving`
- Truth anchor: `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.pushforward_productLaw_pair`
- Truth anchor: `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.readPair`
- Truth anchor: `D5/S3/Entropy/CsirmazIngleton/FiniteSupport.remainder`
- Dependency: [D5/S3/Entropy/Forgetting/CompletionEntropyMinimality](../Forgetting/CompletionEntropyMinimality.md)
- Dependency: [D5/S3/Entropy/Relabeling/InjectiveInvariance](../Relabeling/InjectiveInvariance.md)
- Dependency: [D5/S3/Entropy/Submodularity/MarkovDataProcessing](../Submodularity/MarkovDataProcessing.md)
