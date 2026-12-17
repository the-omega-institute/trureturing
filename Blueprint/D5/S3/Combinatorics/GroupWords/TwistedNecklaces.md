# Twisted homogeneous necklaces

## Abstract

Twisted vertex classes correspond to cyclic words whose ordered product lies in K.

**Theorem 1.1 (The Grinberg–Mao K-product necklace bijection).**

Lean statement: `D5/S3/Combinatorics/GroupWords/TwistedNecklaces.result`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/GroupWords/TwistedNecklaces.result` (`✓ std3`). ∎

*Resolves.* `Problems/grinberg-mao-2024-k-product-necklaces` (proved) by `D5/S3/Combinatorics/GroupWords/TwistedNecklaces.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"grinberg-mao-2024-k-product-necklaces","declaration_gid":"D5/S3/Combinatorics/GroupWords/TwistedNecklaces.result","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Darij Grinberg and Peter Mao (2024). *Necklaces over a group with identity product*. DOI: [10.48550/arXiv.2405.08937](https://doi.org/10.48550/arXiv.2405.08937). URL: <https://arxiv.org/abs/2405.08937>.

*Commentary.*

Take any group G, a conjugation-closed subset K of G, and a positive length n. A twisted vertex word consists of vertices b₀ through bₙ₋₁ and a twist h in K. Set bₙ = h b₀. Common left multiplication by g conjugates h to g h g⁻¹. The other generating move sends the vertices to b₁ through bₙ₋₁ followed by h b₀ and retains h. The target is the quotient of words with ordered product in K by ordinary cyclic rotation.

There is exactly one equivalence of these quotient spaces that sends each twisted representative to the class of its ordered increment word. The word consists of bᵢ⁻¹ bᵢ₊₁, including the terminal increment. The ordered product telescopes to b₀⁻¹ h b₀, which belongs to K. Translation preserves each increment and the twisted shift rotates the list. The inverse uses the ordered prefix products starting at one and takes the full product as twist. On vertices this round trip is translation by b₀⁻¹. On words it recovers every increment. The rule determines the equivalence because every twisted class has a representative.

At K = {1}, the seam closes and the shifts become ordinary rotations. The two quotients then recover the right-rotation orbits of identity-product words and the right-rotation and common-left-multiplication orbits of vertex words in §7. The theorem answers the question at the end of §8 in arXiv v4, p. 24, and in the journal, p. 21 after Theorem 24. It includes length one and empty K.

## References

- Truth anchor: `D5/S3/Combinatorics/GroupWords/TwistedNecklaces.result`
