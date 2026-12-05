# The flat Bernoulli truncation game

## Abstract

The flat Bernoulli game and its losing-position counts.

**Definition 1.1 (Positions).**

Lean statement: `D5/S3/Combinatorics/Games/HetyeiFlatBernoulli/Game.Word`

*Formalization.* `D5/S3/Combinatorics/Games/HetyeiFlatBernoulli/Game.Word` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Gábor Hetyei (2010). *Enumeration by kernel positions for strongly Bernoulli type truncation games on words*. DOI: [10.1016/j.jcta.2010.01.003](https://doi.org/10.1016/j.jcta.2010.01.003). URL: <https://arxiv.org/abs/0912.0573v1>.

*Commentary.*

At rank n a position is a word of length n. At zero-based index i the stored digit lies between zero and i. Adding one to both the index and the digit gives the index and label in Hetyei, arXiv:0912.0573v1, §6. That section credits his earlier paper for the flat game and its generating function.

**Definition 1.2 (Legal cuts).**

Lean statement: `D5/S3/Combinatorics/Games/HetyeiFlatBernoulli/Game.Legal`

*Formalization.* `D5/S3/Combinatorics/Games/HetyeiFlatBernoulli/Game.Legal` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Gábor Hetyei (2010). *Enumeration by kernel positions for strongly Bernoulli type truncation games on words*. DOI: [10.1016/j.jcta.2010.01.003](https://doi.org/10.1016/j.jcta.2010.01.003). URL: <https://arxiv.org/abs/0912.0573v1>.

*Commentary.*

A cut leaves a prefix of length k with 0 < k < n. The first deleted digit, at index k, is strictly smaller than each subsequent digit. The rank-zero and rank-one words are terminal. The cut that deletes only the last letter is always legal at rank at least two.

**Definition 1.3 (Normal play).**

Lean statement: `D5/S3/Combinatorics/Games/HetyeiFlatBernoulli/Game.Losing`

*Formalization.* `D5/S3/Combinatorics/Games/HetyeiFlatBernoulli/Game.Losing` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Gábor Hetyei (2010). *Enumeration by kernel positions for strongly Bernoulli type truncation games on words*. DOI: [10.1016/j.jcta.2010.01.003](https://doi.org/10.1016/j.jcta.2010.01.003). URL: <https://arxiv.org/abs/0912.0573v1>.

*Commentary.*

A word is losing if every legal cut reaches a position that is winning. Recursion on the remaining rank accounts for all successive cuts and makes terminal positions losing.

**Definition 1.4 (Counting kernel positions).**

Lean statement: `D5/S3/Combinatorics/Games/HetyeiFlatBernoulli/Game.kappa`

*Formalization.* `D5/S3/Combinatorics/Games/HetyeiFlatBernoulli/Game.kappa` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Gábor Hetyei (2010). *Enumeration by kernel positions for strongly Bernoulli type truncation games on words*. DOI: [10.1016/j.jcta.2010.01.003](https://doi.org/10.1016/j.jcta.2010.01.003). URL: <https://arxiv.org/abs/0912.0573v1>.

*Commentary.*

The count κ at rank n is the cardinality of the words whose normal-play outcome is losing.

**Theorem 1.5 (Partition by the winning cut).**

$$\forall n\in\mathbb{N}, (n + 1)!=\kappa(n + 1)+\sum_{j\in \operatorname{Fin}\left(n\right)}\,\kappa(j + 1)\,(n - \left(j + 1\right))!\,\operatorname{choose}\left(n + 1, n - j\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Games/HetyeiFlatBernoulli/Game.kappa_recurrence` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Gábor Hetyei (2010). *Enumeration by kernel positions for strongly Bernoulli type truncation games on words*. DOI: [10.1016/j.jcta.2010.01.003](https://doi.org/10.1016/j.jcta.2010.01.003). URL: <https://arxiv.org/abs/0912.0573v1>.

*Commentary.*

A winning word has a unique cut to a losing word. If two cuts worked, the shorter would still be legal from the longer prefix and would contradict its losing status. For each fixed losing prefix of length k, the legal extensions at rank N are counted by (N−k−1)! times the binomial coefficient choosing N−k of N. Summing these counts for 1 ≤ k < N and adding the losing words gives N!.

## References

- Truth anchor: `D5/S3/Combinatorics/Games/HetyeiFlatBernoulli/Game.Legal`
- Truth anchor: `D5/S3/Combinatorics/Games/HetyeiFlatBernoulli/Game.Losing`
- Truth anchor: `D5/S3/Combinatorics/Games/HetyeiFlatBernoulli/Game.Word`
- Truth anchor: `D5/S3/Combinatorics/Games/HetyeiFlatBernoulli/Game.kappa`
- Truth anchor: `D5/S3/Combinatorics/Games/HetyeiFlatBernoulli/Game.kappa_recurrence`
