# Minimum state counts of binary Thue–Morse shifts

## Abstract

The exact minimum state count for every binary Thue–Morse shift.

Let t(n) be the number of ones in the binary expansion of the natural number n, modulo two, with t(0) = 0. Write W for the set of all finite words over {0, 1}. For w = w₁…wₖ, let [w]₂ be the most-significant-digit-first value w₁ 2^(k−1) + … + wₖ. The empty word has value zero, and any number of leading zeros is allowed. At shift c the required output on w is t([w]₂ + c).

**Definition 1.1 (Finite carry-parity formula).**

$$\operatorname{stateCount}\left(c\right)=2\cdot\lvert\{B_{c}(r,e)\mid0\le r<M, e\in\{0,1\}, (e=0\lor r+c\ge M)\}\rvert$$

*Formalization.* `D5/S1/Digit/ThueMorseShiftStateCount.stateCount` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For c ∈ ℕ let L be its binary bit length, with L = 0 at c = 0, and put M = 2^L. The offset set S(c) is the union of {floor(c / 2^k), ceil(c / 2^k)} over all integers k from 0 through L. In particular, 0 and c belong to S(c).

For each integer 0 ≤ r < M take e = 0, and also take e = 1 when r + c ≥ M. The Boolean row B_c(r,e) has entry t((r + s) mod M) ⊕ t(r) ⊕ (e · 1_{r+s≥M}) at each s ∈ S(c), where ⊕ is XOR and 1_{r+s≥M} is the carry indicator. Rows are identified by equality at every offset. The offset-zero entry is zero, and the sole row at c = 0 gives stateCount(0) = 2.

**Theorem 1.2 (All-word residual equivalence).**

$$\forall c,n,m\in\mathbb{N},\quad(\forall w\in W, \operatorname{R}\left(c, n, w\right)=\operatorname{R}\left(c, m, w\right))\iff(\forall s\in \operatorname{S}\left(c\right), \operatorname{t}\left(n + s\right)=\operatorname{t}\left(m + s\right))$$

*Proof.* Machine-checked in Lean as `D5/S1/Digit/ThueMorseShiftStateCount.residual_eq_iff_profile_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For c,n ∈ ℕ and w ∈ W, R(c,n,w) = t(n · 2^|w| + [w]₂ + c) is the shifted parity after a prefix of value n followed by w. The equivalence compares all suffixes in W and all offsets in S(c), for each c,n,m ∈ ℕ.

For a suffix of length k and value v its offset is floor((c + v) / 2^k). Dyadic splitting XORs the same low-bit parity t((c + v) mod 2^k) on both sides. Every offset has a fixed-width witness with v = 0 or v = 2^k − 1 and k ≤ L. Widths greater than L give offset zero or one, with one possible only for c > 0.

**Theorem 1.3 (Attainment and universal lower bound).**

$$\begin{aligned}&\forall c\in\mathbb{N},\quad(\\&\lvert Q_{c}\rvert=\operatorname{stateCount}\left(c\right)\\&\land (\forall w\in W, \operatorname{out}\left(A_{c}, w\right)=\operatorname{t}\left([w]_2+c\right))\\&\land (\forall q\in Q_{c}, \exists w\in W, \operatorname{run}\left(A_{c}, w\right)=q)\\&\land (\forall Q\,\text{finite}, \forall A\in \operatorname{DFAO}\left(Q\right),\\&\quad(\forall w\in W, \operatorname{out}\left(A, w\right)=\operatorname{t}\left([w]_2+c\right))\implies \operatorname{stateCount}\left(c\right)\le\lvert Q\rvert))\end{aligned}$$

*Proof.* Machine-checked in Lean as `D5/S1/Digit/ThueMorseShiftStateCount.exact_state_count` (`✓ std3`). ∎

*Resolves.* `Problems/moradi-rampersad-shallit-2026-binary-thue-morse-shift` (proved) by `D5/S1/Digit/ThueMorseShiftStateCount.exact_state_count`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"moradi-rampersad-shallit-2026-binary-thue-morse-shift","declaration_gid":"D5/S1/Digit/ThueMorseShiftStateCount.exact_state_count","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Delaram Moradi; Narad Rampersad; Jeffrey Shallit (2026). *Complexity of Linear Subsequences of k-Automatic Sequences*. DOI: [10.48550/arXiv.2512.10017](https://doi.org/10.48550/arXiv.2512.10017). URL: <https://arxiv.org/abs/2512.10017v5>.

*Commentary.*

Section 4.2, Open Problem 2 of the acknowledged preprint asks for the exact minimum. The formula and proof are derived in this repository.

For every c ∈ ℕ, let A_c be the constructed deterministic finite automaton with Boolean output (DFAO), with state set Q_c. DFAO(Q) denotes all deterministic automata on the finite state type Q with binary input and Boolean output. Q may be in any universe. For a machine A, run(A,w) is the state reached from its initial state after reading w, and out(A,w) is the output at that state.

The machine stores a pair consisting of the parity t(n) at offset zero and the row s ↦ t(n + s) ⊕ t(n), where n is the prefix value. Writing n = uM + r yields B_c(r,e) with e the XOR of t(u) and t(u + 1) when r + c ≥ M. When r + c < M, all s ∈ S(c) satisfy r + s < M, so every such tuple can use e = 0 even when the high XOR is 1. The adjacent parity pairs at u = 0, 1, 2, 5 realize all four pairs, so each allowed row is attained with both parities at offset zero.

The initial state represents n = 0. For each input bit b ∈ {0, 1}, the new full profile at s reads the old profile at floor((s + b) / 2) and XORs (s + b) mod 2. The new profile represents 2n + b. The output reads offset c. A suffix witnessing a differing offset distinguishes the corresponding prefixes in every correct machine.

## References

- Truth anchor: `D5/S1/Digit/ThueMorseShiftStateCount.exact_state_count`
- Truth anchor: `D5/S1/Digit/ThueMorseShiftStateCount.residual_eq_iff_profile_eq`
- Truth anchor: `D5/S1/Digit/ThueMorseShiftStateCount.stateCount`
- Dependency: [D5/S0/Automata/DFAOStateLowerBound](../../S0/Automata/DFAOStateLowerBound.md)
- Dependency: [D5/S1/Words/ThueMorseDyadic](../Words/ThueMorseDyadic.md)
