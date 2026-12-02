# Cofinite Sumsets of Thue-Morse-like Words

## Abstract

Both colour classes of the delayed Thue-Morse-like word have cofinite sumsets.

**Theorem 1.1 (Positive same-colour summands).**

$$\forall k \in \mathbb{N},\; 2 \le k \Rightarrow \left(\forall n \in \mathbb{N},\; U\left(k, 3\cdot k\right) \le n \Rightarrow \left(\forall c \in Bool,\; \exists a \in \mathbb{N},\; \exists b \in \mathbb{N},\; a+b = n \land \left(x\left(k, a\right) = c \land \left(x\left(k, b\right) = c \land \left(0 < a \land 0 < b\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/ThueMorseLikeCofiniteSumsets.cofinite_sumsets` (`✓ std3`). ∎

*Resolves.* `Problems/dvorakova-kreczman-pelantova-2025-thue-morse-like-cofinite-sumsets` (proved) by `D5/S1/Words/ThueMorseLikeCofiniteSumsets.cofinite_sumsets`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"dvorakova-kreczman-pelantova-2025-thue-morse-like-cofinite-sumsets","declaration_gid":"D5/S1/Words/ThueMorseLikeCofiniteSumsets.cofinite_sumsets","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Lubomíra Dvořáková, Savinien Kreczman, Edita Pelantová (2025). *On two conjectures of Shallit about Thue-Morse-like sequences*. URL: <https://arxiv.org/pdf/2506.04407v1>.

*Commentary.*

The alphabet consists of indices 0 through k-1, each with a primed and an unprimed copy. The image of index zero is the two-letter word with indices zero and one and the original prime tag. At a positive nonterminal index the morphism advances the index and preserves the tag. The terminal index returns to zero and reverses the tag. The projection reads the tag at zero and its complement elsewhere, as in equations (1.1) and (1.2).

Starting from unprimed zero, take the limit of the nested iterates and project its letters to obtain the zero-indexed word x(k,i). The function U(k,j) gives the length of the j-th iterate. It starts with U(k,j)=j+1 for j<k and satisfies U(k,j)=U(k,j-1)+U(k,j-k) for j>=k. The theorem applies to every n at least U(k,3k), including equality, and to each of the two Boolean colours c. The two summands may coincide.

The suffix appended to a projected iterate is the complement of an earlier prefix. In the greedy weight interval this makes shifting one summand flip its colour. Simultaneous induction constructs mixed- and same-colour decompositions, with explicit splits at the exceptional remainders. The constructed mixed pairs are positive away from single weights. When the remainder is a single weight, splitting weights or distributing the low remainder gives positive zero-colour summands. A one-colour summand is positive because position zero has colour zero.

## References

- Truth anchor: `D5/S1/Words/ThueMorseLikeCofiniteSumsets.cofinite_sumsets`
