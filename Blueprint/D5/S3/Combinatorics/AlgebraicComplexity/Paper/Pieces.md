# The paper, Proposition prop:pieces

## Abstract

The paper, Proposition prop:pieces

**Theorem 1.1 (prop_pieces).**

Lean statement: `D5/S3/Combinatorics/AlgebraicComplexity/Paper/Pieces.prop_pieces`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AlgebraicComplexity/Paper/Pieces.prop_pieces` (`✓ std3`). ∎

*Citation.* Claude (Anthropic) (2026). *VP ≠ VNP over every field*. URL: <https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/paper.pdf>.

*Commentary.*

**Paper: Proposition prop:pieces.** "For every tape automaton over A there are constants a, e, C (a and e do not depend on the automaton) such that for all large v there is K with v^e ≤ K ≤ Cv^e and the following holds for all T ≥ v^a with lg T ≤ (lg v)² and all 2 ≤ k ≤ v^64. Cut an input word of at most KT′ symbols, T′ ≤ T, into K consecutive parts. The value of the automaton in KT steps is the sum, over boundary states, valid data ρ as in Lemma lem:runnet, numbers of units, good outcomes, and the contents of cut units, of products of the values of at most kΛ pieces. A piece has at most CK/k blocks and parts, at most KTΛ/v^300 bits in cut units, and at most KTΛ/k bits in all. The units, the pieces and what each table does are computed from the numbers of units and the outcomes by v^C binary operations on numbers below v^C." Here Λ = (lg v)^C, e ≥ 300 (as chosen in the printed proof) and the bound on lg T is not needed; bits in all count every copy that the nodes of the piece ever hold and the zeros in slots. What a table does is given by the units and the number of each move (cons and num), because the kind of each role is one of the fixed list of roles of the relay and the laws. A step is one binary operation on numbers below v^C, in a program that may depend on v, T and k. The proof applies Lemma lem:runnet, then Theorem thm:tree, and calls the nodes heavy as printed.

## References

- Truth anchor: `D5/S3/Combinatorics/AlgebraicComplexity/Paper/Pieces.prop_pieces`
- Dependency: [D5/S3/Combinatorics/AlgebraicComplexity/Nc/Dl/Cost](../Nc/Dl/Cost.md)
- Dependency: [D5/S3/Combinatorics/AlgebraicComplexity/Nc/G/Exact](../Nc/G/Exact.md)
- Dependency: [D5/S3/Combinatorics/AlgebraicComplexity/Paper/HeavyProg](HeavyProg.md)
- Dependency: [D5/S3/Combinatorics/AlgebraicComplexity/Paper/Runnet](Runnet.md)
- Dependency: [D5/S3/Combinatorics/AlgebraicComplexity/Paper/Tree](Tree.md)
