# Nonassociativity of the rack and GL-rack tensor products

## Abstract

The two tensor bracketings of the two-element trivial quandle, itself, and the three-element dihedral quandle are nonisomorphic in Rack and in GLR.

**Definition 1.1 (An objectwise test of associativity).**

$$claim \Leftrightarrow ((\exists f : R_{r} \to L_{r}, \operatorname{Bijective}\left(f\right)) \lor (\exists f : R_{g} \to L_{g}, \operatorname{Bijective}\left(f\right)))$$

*Formalization.* `D5/S3/FiniteGroups/Quandles/TaTensorAssociativityRefutation.claim` (`✓ std3`).

*Citation.* Lực Ta (2026). *Classification and structure of generalized Legendrian racks*. DOI: [10.1007/s13366-026-00864-8](https://doi.org/10.1007/s13366-026-00864-8). URL: <https://arxiv.org/abs/2504.12671v4>.

*Commentary.*

In arXiv:2504.12671v4, §7(7), p. 23, Ta asks whether the ordinary tensor of Definition 6.1 is associative in Rack and GLR. Let T be the two-element trivial quandle and D the dihedral quandle on integers modulo three. Write L for (T ⊗ T) ⊗ D and R for T ⊗ (T ⊗ D). The subscripts r and g denote the bracketings in Rack and GLR. Each existence clause asks for a bijective morphism from the right bracketing to the left. Associativity in either category would imply its corresponding clause. An associator oriented from left to right would have an inverse.

Lean writes a ◃ b for Ta's translation s_a(b). The rack term quotient imposes the rack laws and (T1)–(T2) for translations and their inverses. The tensor property in Proposition 6.5 uses bihomomorphisms, whose slices are morphisms as in Definition 6.3. Lean checks the factorization and its uniqueness for every target rack in the same universe.

For GLR the inputs have identity unary operation. The GL-rack model uses Definitions 3.1–3.2. A GL-bihomomorphism into any target has unary-fixed values by (T3). Composing the rack lift with the target unary automorphism therefore leaves it unchanged by uniqueness on pure tensors. This gives the GL-rack universal property on the same carrier for all target unary structures in the same universe. Conversely, uniqueness in GLR identifies the unary and identity endomorphisms of a tensor of identity-unary inputs. Applying GL universality to identity-unary targets recovers rack universality.

**Theorem 1.2 (Neither bracketing admits the required isomorphism).**

$$\neg ((\exists f : R_{r} \to L_{r}, \operatorname{Bijective}\left(f\right)) \lor (\exists f : R_{g} \to L_{g}, \operatorname{Bijective}\left(f\right)))$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/Quandles/TaTensorAssociativityRefutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/ta-2026-rack-tensor-associativity` (refuted) by `D5/S3/FiniteGroups/Quandles/TaTensorAssociativityRefutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"ta-2026-rack-tensor-associativity","declaration_gid":"D5/S3/FiniteGroups/Quandles/TaTensorAssociativityRefutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Lực Ta (2026). *Classification and structure of generalized Legendrian racks*. DOI: [10.1007/s13366-026-00864-8](https://doi.org/10.1007/s13366-026-00864-8). URL: <https://arxiv.org/abs/2504.12671v4>.

*Commentary.*

Adjoin a point e to D that acts trivially and is fixed by all translations. Call the resulting quandle X. For either bracketing, restriction of a morphism into X to pure triples is injective by two applications of tensor uniqueness. The common comparison set consists of separately homomorphic maps from T × T × D into X. The maps from D to X form a rack under pointwise translations, with closure checked by finite decision. Currying into this rack and then evaluating gives every extension to the left bracketing.

The map that sends (1,1,d) to e and all other triples to d is separately homomorphic. A right extension would take 0 ⊗ q to 2 and 1 ⊗ q to 0, where q = s_(1⊗1)(0 ⊗ 0) uses the inner tensor. The trivial first factor would then require s_2(0) = 0, while the target has s_2(0) = 1. The finite Hom set from the right bracketing into X is thus strictly smaller. A surjective morphism from right to left would give an injection in the opposite direction by precomposition, which is impossible. The GL-rack universal-property bridge transfers the same obstruction.

This settles the associativity subquestion of §7(7) for both ambient categories. Theorem 6.7 treats the medial tensor. The unital nuclei question is outside the scope of this result.

## References

- Truth anchor: `D5/S3/FiniteGroups/Quandles/TaTensorAssociativityRefutation.claim`
- Truth anchor: `D5/S3/FiniteGroups/Quandles/TaTensorAssociativityRefutation.result`
