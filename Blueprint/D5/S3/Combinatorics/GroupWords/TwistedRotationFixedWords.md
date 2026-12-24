# Fixed words of a twisted rotation

## Abstract

The number of words fixed by each power of a rotation that applies a map in every slot, and the criterion for these numbers to be those of the plain rotation.

**Theorem 1.1 (Fixed words of the powers of a twisted rotation).**

$$\forall A \in \operatorname{FiniteType},\; \forall N \in \mathbb{N}, (1 \le N) \Rightarrow (\forall \tau : \operatorname{ZMod}\left(N\right) \to (A \to A), \begin{aligned}&(\forall m \in \mathbb{N},\; \operatorname{card}\left(\{ X : \operatorname{ZMod}\left(N\right) \to A \mid \left(\left(T_{\tau}\right)^{m}\right)\left(X\right) = X \}\right) = \operatorname{card}\left(\{ a : A \mid \left(\left(h_{\tau}\right)^{m/\operatorname{gcd}\left(m, N\right)}\right)\left(a\right) = a \}\right)^{\operatorname{gcd}\left(m, N\right)}) \land\\&(\forall m \in \mathbb{N},\; \operatorname{card}\left(\{ X : \operatorname{ZMod}\left(N\right) \to A \mid \left(\left(T_{\operatorname{id}}\right)^{m}\right)\left(X\right) = X \}\right) = \operatorname{card}\left(A\right)^{\operatorname{gcd}\left(m, N\right)}) \land\\&\operatorname{TFAE}\left((\forall m \in \mathbb{N},\; \operatorname{card}\left(\{ X : \operatorname{ZMod}\left(N\right) \to A \mid \left(\left(T_{\tau}\right)^{m}\right)\left(X\right) = X \}\right) = \operatorname{card}\left(\{ X : \operatorname{ZMod}\left(N\right) \to A \mid \left(\left(T_{\operatorname{id}}\right)^{m}\right)\left(X\right) = X \}\right)), (\operatorname{card}\left(\{ X : \operatorname{ZMod}\left(N\right) \to A \mid \left(T_{\tau}\right)\left(X\right) = X \}\right) = \operatorname{card}\left(\{ X : \operatorname{ZMod}\left(N\right) \to A \mid \left(T_{\operatorname{id}}\right)\left(X\right) = X \}\right)), (h_{\tau} = \operatorname{id})\right)\end{aligned})$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/GroupWords/TwistedRotationFixedWords.card_fixed_twistedRotation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* George Petrides (2022). *A number theoretic view on binary shift registers*. DOI: [10.1007/s12095-022-00562-x](https://doi.org/10.1007/s12095-022-00562-x). URL: <https://doi.org/10.1007/s12095-022-00562-x>.

*Commentary.*

A word X has a letter of the finite set A in each of N slots, numbered modulo N. The map τ(i) from A to itself belongs to slot i and need not be bijective. The twisted rotation T(τ) sends X to the word whose letter in slot i is τ(i) applied to X(i - 1). The composite once around the ring is h(τ), which applies τ(0) first and τ(N - 1) last. The plain rotation is T(id), with the identity in every slot. The exponents of T and h denote iteration, and gcd(0, N) = N. The operator TFAE says that the listed statements are pairwise equivalent.

The letter of T(τ)^m X in slot i is P(X(i - m)), where P is the composite of the m maps in the consecutive slots ending at i, with slots repeated when m exceeds N. Write g for gcd(m, N). The step from i to i + m splits the slots into g cycles of length N/g, and each of the slots 0, ..., g - 1 lies in a different cycle. A word is fixed when each letter is the image of the letter one step before it on its cycle. On one cycle this is a closed ring with a map on each edge, and the number of such labellings is the number of fixed points of the composite around that cycle, by the count of labellings without a broken edge in PermutationRingBrokenEdges. This composite consists of N(m/g) maps in consecutive slots.

It remains to compare such composites for different end slots. If the end moves from i to i + 1, the first map and the new last map both belong to slot i + 1. The composite changes from b after a to a after b, where a is τ(i + 1). The map a is a bijection between the fixed points of the two composites. So their number is the number for the end slot N - 1, where the composite is the iterate of h(τ) with exponent m/g. The product over the g cycles gives the count.

For m = 1 the count is the number of fixed points of h(τ), and the plain rotation has card(A) fixed words. Equality for the first power therefore forces h(τ) to be the identity, and then the counts agree for every power.

Two special cases follow by substitution. They are not separate Lean declarations. If every map is the same involution without fixed points, for example the complement of a block of bits, the count is card(A)^g when mN is even and 0 when mN is odd. If exactly one slot carries this involution and the others the identity, the count is card(A)^g when m/g is even and 0 when m/g is odd. For one-bit slots the plain rotation and the rotation that complements one bit are the pure and the complementary circulating shift registers, whose cycles of each length are counted by Petrides.

The theorem compares numbers of fixed words. It does not count the words of exact period m, which would need a further Möbius inversion.

## References

- Truth anchor: `D5/S3/Combinatorics/GroupWords/TwistedRotationFixedWords.card_fixed_twistedRotation`
- Dependency: [D5/S3/Combinatorics/Graph/Coloring/PermutationRingBrokenEdges](../Graph/Coloring/PermutationRingBrokenEdges.md)
