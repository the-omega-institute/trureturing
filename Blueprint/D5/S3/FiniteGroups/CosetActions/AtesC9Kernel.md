# Ateş, Problem 7.1(b) for the cyclic group of order nine

## Abstract

Among the eighteen cyclic-nine families in Ateş’s Problem 7.1(b), nine keep the left factor embedded and nine kill exactly its subgroup of order three.

**Theorem 1.1 (Classification of the eighteen families).**

Lean statement: `D5/S3/FiniteGroups/CosetActions/AtesC9Kernel.problem71b_family_iff`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/CosetActions/AtesC9Kernel.problem71b_family_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Fırat Ateş (2026). *Relations among coset generators in Zappa–Szép products*. DOI: [10.48550/arXiv.2612.18299](https://doi.org/10.48550/arXiv.2612.18299). URL: <https://arxiv.org/abs/2612.18299v1>.

*Commentary.*

Take G = ℤ/9ℤ, H = 3G, n = 3, and write red for reduction modulo three. Index the right-coset states by i ∈ ℤ/3ℤ and let tᵢ be the representative 0, 1, or 2. Each family of admissible bijections whose base output κ moves a coset and whose outputs include a nonidentity third iterate has a unique sign r ∈ {1, −1} and a unique pair a, b ∈ {0, 1, 2}. For h ∈ ℤ/3ℤ the three formulas in ℤ/9ℤ are κ(3h) = 3rh, κ(1 + 3h) = 2 + 3a + 3rh, and κ(2 + 3h) = 1 + 3b + 3rh. The output at i is θᵢ(g) = κ(tᵢ + g) − κ(tᵢ), as in equation (9).

The cocycle rule determines the family from κ and makes κ covariant under translation by H. The restriction to H is an automorphism, and the induced permutation of ℤ/3ℤ fixes zero and swaps the other two residues. Conversely, every parameter triple gives an admissible family, and every output induces negation modulo three, so its third iterate moves the residue of 1.

**Theorem 1.2 (Kernel of the natural map to the original cube presentation).**

Lean statement: `D5/S3/FiniteGroups/CosetActions/AtesC9Kernel.ates71b_c9`

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/CosetActions/AtesC9Kernel.ates71b_c9` (`✓ std3`). ∎

*Resolves.* `Problems/ates-2026-c9-kernel-problem-7-1-b` (proved) by `D5/S3/FiniteGroups/CosetActions/AtesC9Kernel.ates71b_c9`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"ates-2026-c9-kernel-problem-7-1-b","declaration_gid":"D5/S3/FiniteGroups/CosetActions/AtesC9Kernel.ates71b_c9","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Fırat Ateş (2026). *Relations among coset generators in Zappa–Szép products*. DOI: [10.48550/arXiv.2612.18299](https://doi.org/10.48550/arXiv.2612.18299). URL: <https://arxiv.org/abs/2612.18299v1>.

*Commentary.*

The group M₃ has one symbol A_g for each element of G and one state Xᵢ for each right coset. It imposes A₀ = 1 and A_g A_h = A_(g+h), the mixed relations Xᵢ A_g = A_(θᵢ(g)) X_(i+red(g)) of equation (2), and Xᵢ³ = 1 for all three states. The natural map sends g to A_g. Its kernel is trivial for r = 1 and is H for r = −1, for every a and b.

Sending A_g to red(g) and Xᵢ to −i in the additive group ℤ/3ℤ shows that the kernel is contained in H. For r = −1 the mixed relation at state zero and input 3 makes X₀ conjugate A₃ to its inverse. Because X₀³ = 1 and A₃³ = 1, this forces A₃ = 1.

For r = 1, use D = diag(4, 4, 6) and the permutation matrix P for the cycle sending the first basis vector to the second, the second to the third, and the third to the first, in SL₃(ℤ/19ℤ). Send A_g to D^g and Xᵢ to D^(−κ(tᵢ)) P D^tᵢ, in the factor order of equation (11). The scalar matrix D³ = 7I commutes with P, which verifies the mixed relations. Each state image is conjugate to D^k P for some k. In its cube, the three cyclically permuted diagonals multiply to the identity because det(D^k) = 1. The witness therefore factors through M₃, and D has order nine.

Together the two theorems settle all eighteen instances cited on printed page 33. The general kernel question in Problem 7.1(b) remains open.

## References

- Truth anchor: `D5/S3/FiniteGroups/CosetActions/AtesC9Kernel.ates71b_c9`
- Truth anchor: `D5/S3/FiniteGroups/CosetActions/AtesC9Kernel.problem71b_family_iff`
