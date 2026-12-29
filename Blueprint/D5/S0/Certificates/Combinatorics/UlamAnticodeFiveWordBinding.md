# Binding ranks to permutation words

## Abstract

The lexicographic ranks in the finite certificate are exactly the five-letter permutation words.

A rank v in UlamAnticodeFiveCertificate.Vertex (Fin 120) reads the row at index v.val in UlamAnticodeFiveCertificate.words. The array has 120 rows, so UlamAnticodeFiveCertificate.vertexWord v always reads an existing row. Each row has type UlamAnticodeFive.Word (List (Fin 5)). The function UlamAnticodeFiveCertificate.word reads a permutation p as the ordered list of its values at positions zero through four.

**Theorem 1.1 (Every rank has the matching permutation).**

Lean statement: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveWordBinding.wordBinding`

*Proof.* Machine-checked in Lean as `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveWordBinding.wordBinding` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

D5.S0.Certificates.Combinatorics.UlamAnticodeFiveWordBinding.wordBinding has type UlamAnticodeFiveCertificate.WordBinding. This proposition asserts an equivalence e from Fin 120 to Equiv.Perm (Fin 5) such that for every rank v, UlamAnticodeFiveCertificate.word (e v) = UlamAnticodeFiveCertificate.vertexWord v. Each row contains every symbol exactly once. Sending position i to the letter in slot i therefore defines a permutation whose word agrees with that row entry by entry. Distinct rows give distinct permutations. There are 120 ranks and 5! permutations, so the injection is surjective.

## References

- Truth anchor: `D5/S0/Certificates/Combinatorics/UlamAnticodeFiveWordBinding.wordBinding`
- Dependency: [D5/S0/Certificates/Combinatorics/UlamAnticodeFiveCertificate](UlamAnticodeFiveCertificate.md)
