# Finite Pell Word Rewrite Lengths

## Abstract

Refute the conjectured lengths of the finite Pell word rewrite iterates.

**Definition 1.1 (One greedy pass).**

$$\begin{aligned}\operatorname{rewrite}\left([]\right) = []\\\forall b \in Bool,\; \operatorname{rewrite}\left([b]\right) = [b]\\\forall v \in \operatorname{List}\left(Bool\right),\; \operatorname{rewrite}\left(false :: false :: v\right) = [false,false,true,false] ++ \operatorname{rewrite}\left(v\right)\\\forall v \in \operatorname{List}\left(Bool\right),\; \operatorname{rewrite}\left(false :: true :: v\right) = [false,false,true] ++ \operatorname{rewrite}\left(v\right)\\\forall v \in \operatorname{List}\left(Bool\right),\; \operatorname{rewrite}\left(true :: false :: v\right) = [false,true,false] ++ \operatorname{rewrite}\left(v\right)\\\forall v \in \operatorname{List}\left(Bool\right),\; \operatorname{rewrite}\left(true :: true :: v\right) = true :: \operatorname{rewrite}\left(true :: v\right)\end{aligned}$$

*Formalization.* `D5/S1/Words/KimberlingA289004Refutation.rewrite` (`✓ std3`).

*Citation.* Clark Kimberling (2017). *OEIS A289004: conjectured lengths of finite Pell word rewrite iterates*. URL: <https://oeis.org/A289004>.

*Commentary.*

False represents 0 and true represents 1. The scan consumes a matching pair at the current input position and resumes after the pair. At 11 it copies the first letter and resumes at the second. It copies either terminal singleton. The scan operates on the original input throughout the pass.

**Definition 1.2 (The iterates from 00).**

$$\begin{aligned}\operatorname{word}\left(0\right) = [false,false]\\\forall n \in \mathbb{N},\; \operatorname{word}\left(n + 1\right) = \operatorname{rewrite}\left(\operatorname{word}\left(n\right)\right)\end{aligned}$$

*Formalization.* `D5/S1/Words/KimberlingA289004Refutation.word` (`✓ std3`).

*Citation.* Clark Kimberling (2017). *OEIS A289004: conjectured lengths of finite Pell word rewrite iterates*. URL: <https://oeis.org/A289004>.

*Commentary.*

A289001 starts with the length-two word 00 at index zero.

**Definition 1.3 (The proposed recurrence sequence).**

$$\begin{aligned}(\operatorname{a}\left(0\right),...,\operatorname{a}\left(9\right)) = (2,4,7,11,18,31,52,89,151,257)\\\forall n \in \mathbb{N},\; \operatorname{a}\left(n + 10\right) = 2 \cdot \operatorname{a}\left(n + 9\right) - \operatorname{a}\left(n + 8\right) + 2 \cdot \operatorname{a}\left(n + 6\right) - \operatorname{a}\left(n + 5\right) + \operatorname{a}\left(n + 3\right) - \operatorname{a}\left(n + 2\right) - \operatorname{a}\left(n\right)\end{aligned}$$

*Formalization.* `D5/S1/Words/KimberlingA289004Refutation.a` (`✓ std3`).

*Citation.* Clark Kimberling (2017). *OEIS A289004: conjectured lengths of finite Pell word rewrite iterates*. URL: <https://oeis.org/A289004>.

*Commentary.*

A289004 gives an order-ten recurrence with offset zero. Its Mathematica initial vector and published b-file give a(8) = 151 and a(9) = 257.

**Definition 1.4 (The conjectured length identity).**

$$claim = (\forall n \in \mathbb{N},\; (\Vert\operatorname{word}\left(n\right)\Vert:\mathbb{Z}) = \operatorname{a}\left(n\right))$$

*Formalization.* `D5/S1/Words/KimberlingA289004Refutation.claim` (`✓ std3`).

*Citation.* Clark Kimberling (2017). *OEIS A289004: conjectured lengths of finite Pell word rewrite iterates*. URL: <https://oeis.org/A289004>.

*Commentary.*

The conjecture in A289004 asks whether the length of each iterate equals the corresponding term of the recurrence sequence.

**Theorem 1.5 (A disagreement between indices 24 and 35).**

$$\neg (\forall n \in \mathbb{N},\; (\Vert\operatorname{word}\left(n\right)\Vert:\mathbb{Z}) = \operatorname{a}\left(n\right))$$

*Proof.* Machine-checked in Lean as `D5/S1/Words/KimberlingA289004Refutation.result` (`✓ std3`). ∎

*Resolves.* `Problems/oeis-a289004-pell-greedy-rewrite-length-refutation` (refuted) by `D5/S1/Words/KimberlingA289004Refutation.result`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"oeis-a289004-pell-greedy-rewrite-length-refutation","declaration_gid":"D5/S1/Words/KimberlingA289004Refutation.result","resolution_kind":"refuted"} -->

*Source.* Repository-derived.

*Acknowledgement.* Clark Kimberling (2017). *OEIS A289004: conjectured lengths of finite Pell word rewrite iterates*. URL: <https://oeis.org/A289004>.

*Commentary.*

Every iterate avoids consecutive ones. Each supported pair emits one 1 in a block that begins with 0. If the terminal singleton is 1, the preceding pair ends in 0 in the input, and its image also ends in 0. The empty and singleton cases preserve avoidance directly. Consequently the scan consumes aligned pairs and copies at most one terminal letter. Let L count letters, C count ones, and let e and t count the letters and ones in the copied tail. The next counts satisfy 2 C′ = L − e + 2t, L′ = 2L − C − e + t, and 2L′ ≥ 3L − 1. These equations bound the length residual for Q = 2X² − 4X + 1 between −3 and 1, where X shifts the sequence forward. If the A289004 recurrence residual vanishes at two consecutive indices, division of its polynomial by Q and a Bézout identity bound the length at the first index by 7095. Agreement throughout 24 through 35 would give both vanishings at 24 and 25, while the growth inequality gives L(24) > 10001.

## References

- Truth anchor: `D5/S1/Words/KimberlingA289004Refutation.a`
- Truth anchor: `D5/S1/Words/KimberlingA289004Refutation.claim`
- Truth anchor: `D5/S1/Words/KimberlingA289004Refutation.result`
- Truth anchor: `D5/S1/Words/KimberlingA289004Refutation.rewrite`
- Truth anchor: `D5/S1/Words/KimberlingA289004Refutation.word`
