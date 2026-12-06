# Csirmaz journal equation (4)

## Abstract

The six-variable journal inequality holds for discrete and almost-entropic profiles.

The journal row uses S=T+B and has expanded B coefficient k(2^k-1). For k=1 the row is T+3A+B+U. The intermediate Pascal estimate has B coefficient (k-1)2^k+1, so the proof adds the nonnegative term (2^k-k-1)B. The arXiv 2607.16773v1 row uses S=T+A-B and has different coefficients.

**Definition 1.1 (The real mass of a PMF atom).**

Lean statement: `D5/S3/Entropy/CsirmazIngleton/JournalEquationFour.realMass`

*Formalization.* `D5/S3/Entropy/CsirmazIngleton/JournalEquationFour.realMass` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A probability mass is finite, so its nonnegative extended real value has a real representative.

**Definition 1.2 (A Shannon entropy summand).**

Lean statement: `D5/S3/Entropy/CsirmazIngleton/JournalEquationFour.entropyAtom`

*Formalization.* `D5/S3/Entropy/CsirmazIngleton/JournalEquationFour.entropyAtom` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Apply negative multiplication by the natural logarithm to the real mass. The zero atom contributes zero.

**Definition 1.3 (Entropy of a discrete law).**

Lean statement: `D5/S3/Entropy/CsirmazIngleton/JournalEquationFour.discreteEntropy`

*Formalization.* `D5/S3/Entropy/CsirmazIngleton/JournalEquationFour.discreteEntropy` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Sum the Shannon entropy atoms indexed by the sample type. The finite entropy hypotheses ensure the corresponding real series is summable.

**Definition 1.4 (The 63 nonempty coordinates).**

Lean statement: `D5/S3/Entropy/CsirmazIngleton/JournalEquationFour.NonemptyCoordinate`

*Formalization.* `D5/S3/Entropy/CsirmazIngleton/JournalEquationFour.NonemptyCoordinate` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Index by the nonempty subsets of the six labels.

**Definition 1.5 (Restriction to nonempty blocks).**

Lean statement: `D5/S3/Entropy/CsirmazIngleton/JournalEquationFour.nonemptyCoordinates`

*Formalization.* `D5/S3/Entropy/CsirmazIngleton/JournalEquationFour.nonemptyCoordinates` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Read the profile on this coordinate set. The empty coordinate is prescribed separately.

**Definition 1.6 (Finite entropy vectors).**

Lean statement: `D5/S3/Entropy/CsirmazIngleton/JournalEquationFour.finiteEntropyVectors`

*Formalization.* `D5/S3/Entropy/CsirmazIngleton/JournalEquationFour.finiteEntropyVectors` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The finite entropy vectors are exactly the scaled restrictions of all normalized finite-law profiles with arbitrary finite alphabets.

**Definition 1.7 (The almost-entropic profiles).**

Lean statement: `D5/S3/Entropy/CsirmazIngleton/JournalEquationFour.AlmostEntropic`

*Formalization.* `D5/S3/Entropy/CsirmazIngleton/JournalEquationFour.AlmostEntropic` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The empty value is zero and the remaining coordinates lie in the Euclidean closure of the finite entropy vectors at the chosen scale.

**Theorem 1.8 (Journal equation (4) on the entropy closure).**

$$\forall (b: \mathbb{R}), ((1 < b) \Rightarrow (\forall (H: \operatorname{Profile}\left(Original\right)), ((\operatorname{AlmostEntropic}\left((\log b)^{-1}, H\right)) \Rightarrow (\forall (k: \mathbb{N}), ((1 \le k) \Rightarrow (\operatorname{journalFour}\left(H, k\right)))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Entropy/CsirmazIngleton/JournalEquationFour.journal_four_almostEntropic_base` (`✓ std3`). ∎

*Resolves.* `Problems/csirmaz-2026-journal-equation-four` (proved) by `D5/S3/Entropy/CsirmazIngleton/JournalEquationFour.journal_four_almostEntropic_base` and `D5/S3/Entropy/CsirmazIngleton/JournalEquationFour.journal_four_discrete`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"csirmaz-2026-journal-equation-four","declaration_gid":"D5/S3/Entropy/CsirmazIngleton/JournalEquationFour.journal_four_almostEntropic_base","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"csirmaz-2026-journal-equation-four","declaration_gid":"D5/S3/Entropy/CsirmazIngleton/JournalEquationFour.journal_four_discrete","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Commentary.*

Fix a depth and a base greater than one. The finite profiles satisfy the row and its linear functional is continuous on the 63 coordinates, so its nonnegative halfspace contains their closure.

**Definition 1.9 (Marginal entropies of a discrete law).**

Lean statement: `D5/S3/Entropy/CsirmazIngleton/JournalEquationFour.discreteProfile`

*Formalization.* `D5/S3/Entropy/CsirmazIngleton/JournalEquationFour.discreteProfile` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each block indexes the coordinates selected in a single joint PMF pushforward.

**Definition 1.10 (Finite entropy for every marginal).**

Lean statement: `D5/S3/Entropy/CsirmazIngleton/JournalEquationFour.FiniteMarginalEntropy`

*Formalization.* `D5/S3/Entropy/CsirmazIngleton/JournalEquationFour.FiniteMarginalEntropy` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For every block of labels, the real entropy atoms of its marginal PMF form a summable family.

**Theorem 1.11 (Journal equation (4) for discrete laws).**

$$\forall (\omega: Type), (\forall (F: Original \to Type), (\forall (p: \operatorname{PMF}\left(\omega\right)), (\forall (f: \omega \to (\forall i:Original,\operatorname{F}\left(i\right))), ((\operatorname{FiniteMarginalEntropy}\left(p, f\right)) \Rightarrow (\forall (b: \mathbb{R}), ((1 < b) \Rightarrow (\forall (k: \mathbb{N}), ((1 \le k) \Rightarrow (\operatorname{journalFour}\left((\log b)^{-1}\cdot\operatorname{discreteProfile}\left(p, f\right), k\right))))))))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Entropy/CsirmazIngleton/JournalEquationFour.journal_four_discrete` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Finite coarsenings preserve any prescribed finite set of marginal atoms once their symbols are retained. The summable residual bounds the entropy lost to merging. This gives simultaneous coordinate convergence to the discrete profile, so the same closed halfspace proves the journal row in the chosen base.

Source: Laszlo Csirmaz, Revisiting the Stability of the Ingleton Inequality: A Tropicalization-Free Approach, Mathematics 14(16), article 3015, section 6, equation (4), DOI 10.3390/math14163015.

## References

- Truth anchor: `D5/S3/Entropy/CsirmazIngleton/JournalEquationFour.AlmostEntropic`
- Truth anchor: `D5/S3/Entropy/CsirmazIngleton/JournalEquationFour.FiniteMarginalEntropy`
- Truth anchor: `D5/S3/Entropy/CsirmazIngleton/JournalEquationFour.NonemptyCoordinate`
- Truth anchor: `D5/S3/Entropy/CsirmazIngleton/JournalEquationFour.discreteEntropy`
- Truth anchor: `D5/S3/Entropy/CsirmazIngleton/JournalEquationFour.discreteProfile`
- Truth anchor: `D5/S3/Entropy/CsirmazIngleton/JournalEquationFour.entropyAtom`
- Truth anchor: `D5/S3/Entropy/CsirmazIngleton/JournalEquationFour.finiteEntropyVectors`
- Truth anchor: `D5/S3/Entropy/CsirmazIngleton/JournalEquationFour.journal_four_almostEntropic_base`
- Truth anchor: `D5/S3/Entropy/CsirmazIngleton/JournalEquationFour.journal_four_discrete`
- Truth anchor: `D5/S3/Entropy/CsirmazIngleton/JournalEquationFour.nonemptyCoordinates`
- Truth anchor: `D5/S3/Entropy/CsirmazIngleton/JournalEquationFour.realMass`
- Dependency: [D5/S3/Entropy/CsirmazIngleton/FiniteLaw](FiniteLaw.md)
