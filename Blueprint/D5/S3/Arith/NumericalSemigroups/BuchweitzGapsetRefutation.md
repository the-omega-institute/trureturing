# A noninterval Buchweitz set

## Abstract

A numerical semigroup has Buchweitz set {2, 6} and a nonunimodal Buchweitz function.

**Definition 1.1 (Buchweitz signed excess).**

$$\forall G \in \operatorname{Finset}\left(\mathbb{N}\right),\; \forall n \in \mathbb{N},\; \operatorname{beta}\left(G, n\right) = \left|nG\right| - (2n - 1)(\left|G\right| - 1)$$

*Formalization.* `D5/S3/Arith/NumericalSemigroups/BuchweitzGapsetRefutation.beta` (`✓ std3`).

*Citation.* Shalom Eliahou, Juan Ignacio García-García, Daniel Marín-Aragón, and Alberto Vigneron-Tenorio (2023). *The Buchweitz Set of a Numerical Semigroup*. DOI: [10.1007/s00574-022-00322-8](https://doi.org/10.1007/s00574-022-00322-8). URL: <https://arxiv.org/abs/2011.09187v2>.

*Commentary.*

For a finite set G of natural numbers, nG consists of sums of exactly n elements of G with repetitions allowed. The subtraction and multiplication in the excess are in the integers. Definition 1.1 uses positive indices.

**Definition 1.2 (Positive support from index two).**

$$\forall G \in \operatorname{Finset}\left(\mathbb{N}\right),\; \operatorname{buchweitzSet}\left(G\right) = \{n\in\mathbb{N}\mid(2 \le n) \land (0 < \operatorname{beta}\left(G, n\right))\}$$

*Formalization.* `D5/S3/Arith/NumericalSemigroups/BuchweitzGapsetRefutation.buchweitzSet` (`✓ std3`).

*Citation.* Shalom Eliahou, Juan Ignacio García-García, Daniel Marín-Aragón, and Alberto Vigneron-Tenorio (2023). *The Buchweitz Set of a Numerical Semigroup*. DOI: [10.1007/s00574-022-00322-8](https://doi.org/10.1007/s00574-022-00322-8). URL: <https://arxiv.org/abs/2011.09187v2>.

*Commentary.*

Notation 1.2 starts the Buchweitz set at n = 2 and uses a strict positivity test.

**Definition 1.3 (Question 4.1 on numerical-semigroup gapsets).**

$$(\operatorname{intervalClaim}) \Leftrightarrow (\forall S \in \operatorname{AddSubmonoid}\left(\mathbb{N}\right),\; \forall G \in \operatorname{Finset}\left(\mathbb{N}\right),\; (\operatorname{carrier}\left(G\right) = \mathbb{N}\setminus\operatorname{carrier}\left(S\right)) \Rightarrow (\operatorname{OrdConnected}\left(\operatorname{buchweitzSet}\left(G\right)\right)))$$

*Formalization.* `D5/S3/Arith/NumericalSemigroups/BuchweitzGapsetRefutation.intervalClaim` (`✓ std3`).

*Citation.* Shalom Eliahou, Juan Ignacio García-García, Daniel Marín-Aragón, and Alberto Vigneron-Tenorio (2023). *The Buchweitz Set of a Numerical Semigroup*. DOI: [10.1007/s00574-022-00322-8](https://doi.org/10.1007/s00574-022-00322-8). URL: <https://arxiv.org/abs/2011.09187v2>.

*Commentary.*

OrdConnected means that every integer between two members of the support also belongs to the support. The finite complement condition makes S a numerical semigroup.

**Definition 1.4 (Weak unimodality on positive indices).**

$$\forall f \in \mathbb{N}\to\mathbb{Z},\; (\operatorname{WeaklyUnimodal}\left(f\right)) \Leftrightarrow (\exists p \in \mathbb{N},\; (1 \le p) \land ((\operatorname{MonotoneOn}\left(f, [1,p]\right)) \land (\operatorname{AntitoneOn}\left(f, [p,\infty)\right))))$$

*Formalization.* `D5/S3/Arith/NumericalSemigroups/BuchweitzGapsetRefutation.WeaklyUnimodal` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Shalom Eliahou, Juan Ignacio García-García, Daniel Marín-Aragón, and Alberto Vigneron-Tenorio (2023). *The Buchweitz Set of a Numerical Semigroup*. DOI: [10.1007/s00574-022-00322-8](https://doi.org/10.1007/s00574-022-00322-8). URL: <https://arxiv.org/abs/2011.09187v2>.

*Commentary.*

The sequence must be weakly increasing on [1,p] and weakly decreasing on [p,∞), with both intervals including the same peak index p.

**Definition 1.5 (Question 4.2 on numerical-semigroup gapsets).**

$$(\operatorname{unimodalityClaim}) \Leftrightarrow (\forall S \in \operatorname{AddSubmonoid}\left(\mathbb{N}\right),\; \forall G \in \operatorname{Finset}\left(\mathbb{N}\right),\; (\operatorname{carrier}\left(G\right) = \mathbb{N}\setminus\operatorname{carrier}\left(S\right)) \Rightarrow (\operatorname{WeaklyUnimodal}\left(\operatorname{beta}\left(G\right)\right)))$$

*Formalization.* `D5/S3/Arith/NumericalSemigroups/BuchweitzGapsetRefutation.unimodalityClaim` (`✓ std3`).

*Citation.* Shalom Eliahou, Juan Ignacio García-García, Daniel Marín-Aragón, and Alberto Vigneron-Tenorio (2023). *The Buchweitz Set of a Numerical Semigroup*. DOI: [10.1007/s00574-022-00322-8](https://doi.org/10.1007/s00574-022-00322-8). URL: <https://arxiv.org/abs/2011.09187v2>.

*Commentary.*

The assertion concerns the signed excess sequence on all positive indices, including zero and negative values. The k = 1 instance of Proposition 3.7 already has a strict valley at indices 2, 3 and 9, with excesses −2, −4 and 2. [Proposition 3.7](https://arxiv.org/pdf/2011.09187v2#page=8)

**Definition 1.6 (Disjunction of the two universal assertions).**

$$(\operatorname{claim}) \Leftrightarrow ((\operatorname{intervalClaim}) \lor (\operatorname{unimodalityClaim}))$$

*Formalization.* `D5/S3/Arith/NumericalSemigroups/BuchweitzGapsetRefutation.claim` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Shalom Eliahou, Juan Ignacio García-García, Daniel Marín-Aragón, and Alberto Vigneron-Tenorio (2023). *The Buchweitz Set of a Numerical Semigroup*. DOI: [10.1007/s00574-022-00322-8](https://doi.org/10.1007/s00574-022-00322-8). URL: <https://arxiv.org/abs/2011.09187v2>.

*Commentary.*

The negation of this disjunction refutes each universal assertion.

**Definition 1.7 (The multiplicity-87 gapset).**

$$\operatorname{gaps} = [1,86]\cup\left\{102, 104, 106, 162, 163, 172, 173\right\}$$

*Formalization.* `D5/S3/Arith/NumericalSemigroups/BuchweitzGapsetRefutation.gaps` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Shalom Eliahou, Juan Ignacio García-García, Daniel Marín-Aragón, and Alberto Vigneron-Tenorio (2023). *The Buchweitz Set of a Numerical Semigroup*. DOI: [10.1007/s00574-022-00322-8](https://doi.org/10.1007/s00574-022-00322-8). URL: <https://arxiv.org/abs/2011.09187v2>.

*Commentary.*

This finite set G has 93 elements. The complement has least positive member 87 and has conductor 174.

**Definition 1.8 (The numerical semigroup with these gaps).**

$$\operatorname{carrier}\left(\operatorname{semigroup}\right) = \mathbb{N}\setminus\operatorname{gaps}$$

*Formalization.* `D5/S3/Arith/NumericalSemigroups/BuchweitzGapsetRefutation.semigroup` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Shalom Eliahou, Juan Ignacio García-García, Daniel Marín-Aragón, and Alberto Vigneron-Tenorio (2023). *The Buchweitz Set of a Numerical Semigroup*. DOI: [10.1007/s00574-022-00322-8](https://doi.org/10.1007/s00574-022-00322-8). URL: <https://arxiv.org/abs/2011.09187v2>.

*Commentary.*

The complement contains zero and all integers from 174 onward. Two positive members sum to at least 174, which proves closure under addition.

**Theorem 1.9 (A counterexample to Questions 4.1 and 4.2).**

$$\neg \operatorname{claim}$$

*Proof.* Machine-checked in Lean as `D5/S3/Arith/NumericalSemigroups/BuchweitzGapsetRefutation.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Shalom Eliahou, Juan Ignacio García-García, Daniel Marín-Aragón, and Alberto Vigneron-Tenorio (2023). *The Buchweitz Set of a Numerical Semigroup*. DOI: [10.1007/s00574-022-00322-8](https://doi.org/10.1007/s00574-022-00322-8). URL: <https://arxiv.org/abs/2011.09187v2>.

*Commentary.*

Starting with the singleton {0}, take the union of translates of the current sumset by the gaps at each step. Lean proves that the bitset recurrence implements those unions and checks the six cardinalities 279, 460, 643, 828, 1015 and 1193 at indices 2 through 7. The corresponding excesses are 3, 0, −1, 0, 3 and −3.

For every n ≥ 8, the inclusion nG ⊆ [n,173n] gives β(n) ≤ 93 − 12n < 0. The support is therefore exactly {2,6}. In Question 4.1 the interior index 3 is absent. In Question 4.2 a peak p ≥ 3 would require β(2) ≤ β(3), and a peak p < 3 would require β(3) ≥ β(6). The strict valley 3, 0, 3 contradicts both possibilities.

The witness also refutes the broader finite-integer-set versions of both questions because the embedding of the natural numbers into the integers preserves the cardinalities of the repeated sumsets. [Question 4.1 dossier](../../../../../Problems/eliahou-et-al-buchweitz-interval.md) · [Question 4.2 dossier](../../../../../Problems/eliahou-et-al-buchweitz-unimodality.md)

## Question 4.3 on prescribed finite supports

Question 4.3 asks for each finite T ⊆ {2,3,…}, including the empty set, for a finite subset of the nonnegative integers with Buchweitz set T. Its stronger version requires the realizing set to be a numerical-semigroup gapset. [Question 4.3](https://arxiv.org/pdf/2011.09187v2#page=12)

The multiplicity-87 gapset realizes T = {2,6}. An independent calculation for the smaller gapset [1,39] ∪ {46,50,73,74,78,79} at multiplicity 40 gives excesses 1, 0 and 1 at indices 2, 3 and 4. The bound β(n) ≤ 45 − 10n for n ≥ 5 then gives T = {2,4}. These realizations settle two choices of T. [Independent multiplicity-40 calculation](https://github.com/the-omega-institute/trureturing/issues/36960#issuecomment-7297374786)

## References

- Truth anchor: `D5/S3/Arith/NumericalSemigroups/BuchweitzGapsetRefutation.WeaklyUnimodal`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/BuchweitzGapsetRefutation.beta`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/BuchweitzGapsetRefutation.buchweitzSet`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/BuchweitzGapsetRefutation.claim`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/BuchweitzGapsetRefutation.gaps`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/BuchweitzGapsetRefutation.intervalClaim`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/BuchweitzGapsetRefutation.result`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/BuchweitzGapsetRefutation.semigroup`
- Truth anchor: `D5/S3/Arith/NumericalSemigroups/BuchweitzGapsetRefutation.unimodalityClaim`
