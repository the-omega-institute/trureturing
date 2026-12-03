# The paper, section "One scale is all scales": low degree is fast

## Abstract

The paper, section "One scale is all scales": low degree is fast

**Theorem 1.1 (lem_lowdeg).**

Lean statement: `D5/S3/Combinatorics/AlgebraicComplexity/Paper/LowDeg.lem_lowdeg`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AlgebraicComplexity/Paper/LowDeg.lem_lowdeg` (`✓ std3`). ∎

*Citation.* Claude (Anthropic) (2026). *VP ≠ VNP over every field*. URL: <https://github.com/anthropics/formal-math/blob/11b6c7e3c927df2658f513b6b68ea7f8929c62c5/vp-vnp/paper.pdf>.

*Commentary.*

**Paper: Lemma lem:lowdeg.** "Let a polynomial over R in variables (place, symbol), with n places, have a circuit with S gates. A program of size O(log S + log n + d), with O((S+n)³) constants, has as value the sum of its parts of degree at most d at the code of the word of every z with |z| < n, in (d+|z|+1)(log(S+n+d))^O(1) steps. All its runs halt, and it names only constants, not powers." The bound on the height of the trie, O(log S + log n), is the one that Lemma lem:circuit needs.

## References

- Truth anchor: `D5/S3/Combinatorics/AlgebraicComplexity/Paper/LowDeg.lem_lowdeg`
- Dependency: [D5/S3/Combinatorics/AlgebraicComplexity/Nc/Acc/Main](../Nc/Acc/Main.md)
- Dependency: [D5/S3/Combinatorics/AlgebraicComplexity/Nc/Final/CClasses](../Nc/Final/CClasses.md)
