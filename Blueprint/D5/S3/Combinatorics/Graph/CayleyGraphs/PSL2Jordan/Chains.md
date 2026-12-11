# Universal zero Jordan chains

## Abstract

Universal zero Jordan chains

**Theorem 1.1 (Chains for the forward projective action).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Chains.projective_chain_family`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Chains.projective_chain_family` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let F be a finite field of cardinality q with q ≡ 3 mod 4. Over ℂ, there is a linear map J from the mean-zero functions on the projective line to functions on projective pairs. The forward operator composed twice with J is zero, and composed once with J it is injective.

**Theorem 1.2 (Number of independent bottoms).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Chains.chain_parameter_finrank`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Chains.chain_parameter_finrank` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a finite field F of cardinality q, the projective line consists of the q affine points and infinity. Its space of complex mean-zero functions has dimension q.

**Theorem 1.3 (Chains for the literal column operator).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Chains.B_q_chain_family`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Chains.B_q_chain_family` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let F be a finite field of cardinality q with q ≡ 3 mod 4. Over ℂ, there is a linear map J from the mean-zero functions on the projective line to functions on projective pairs such that B_q composed twice with J is zero and B_q composed once with J is injective.

**Theorem 1.4 (Rank bound for B_q).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Chains.B_q_rank_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Chains.B_q_rank_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Andriaherimanana Sarobidy Razafimahatratra (2026). *An infinite family of non-diagonalizable vertex-primitive arc-transitive digraphs*. DOI: [10.48550/arXiv.2612.10138](https://doi.org/10.48550/arXiv.2612.10138). URL: <https://arxiv.org/abs/2612.10138v1>.

*Commentary.*

Let F be a finite field of cardinality q with q ≡ 3 mod 4. Over ℂ, rank(B_q) minus rank(B_q²) is at least q for the literal column permutation sum B_q. This is the rank bound in Question 4.2. Whether the bound is always attained remains open.

**Theorem 1.5 (Chains for Section 2 adjacency).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Chains.cayley_chain_family`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Chains.cayley_chain_family` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let F be a finite field of cardinality q with q ≡ 3 mod 4. Over ℂ, for each projective base pair there is a linear map J from the mean-zero functions on the projective line to functions on the Cayley vertices. The exact Section 2 adjacency A composed twice with J is zero, and composed once with J it is injective.

**Theorem 1.6 (Rank bound for the Cayley matrix).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Chains.cayley_rank_gap`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Chains.cayley_rank_gap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let F be a finite field of cardinality q with q ≡ 3 mod 4. Over ℂ, rank(A) minus rank(A²) is at least q for the exact Section 2 Cayley adjacency A. The inequality can be strict. For q = 3, exact rational elimination gives ranks 36 and 9, which are preserved over ℂ.

**Theorem 1.7 (Detection at zero).**

Lean statement: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Chains.cayley_nondiagonalizable`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Chains.cayley_nondiagonalizable` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Andriaherimanana Sarobidy Razafimahatratra (2026). *An infinite family of non-diagonalizable vertex-primitive arc-transitive digraphs*. DOI: [10.48550/arXiv.2612.10138](https://doi.org/10.48550/arXiv.2612.10138). URL: <https://arxiv.org/abs/2612.10138v1>.

*Commentary.*

Let F be a finite field of cardinality q with q ≡ 3 mod 4. Over ℂ, the eigenspaces of the exact Section 2 Cayley adjacency A fail to span the vertex-function space. This proves Conjecture 4.1. A nonzero chain bottom lies in the image and in the zero eigenspace, giving the detection requested in Question 4.2.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Chains.B_q_chain_family`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Chains.B_q_rank_gap`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Chains.cayley_chain_family`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Chains.cayley_nondiagonalizable`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Chains.cayley_rank_gap`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Chains.chain_parameter_finrank`
- Truth anchor: `D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/Chains.projective_chain_family`
- Dependency: [D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/NilpotentBlock](NilpotentBlock.md)
- Dependency: [D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/ProjectiveAction](ProjectiveAction.md)
- Dependency: [D5/S3/Combinatorics/Graph/CayleyGraphs/PSL2Jordan/SourceMatrices](SourceMatrices.md)
- Dependency: [D5/S3/LinearAlgebra/Matrix/ZeroJordanChains](../../../../LinearAlgebra/Matrix/ZeroJordanChains.md)
