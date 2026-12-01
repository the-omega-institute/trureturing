# The covariance determinant for a finite palette

## Abstract

For k labels and two lists of k slots, the alternating difference between shared and independent preparation has zero expectation for every calibrated pair of observation tables.

**Definition 1.1 (A single slot).**

Lean statement: `D5/S3/Observer/Tomography/PaletteCovariance.mean`

*Formalization.* `D5/S3/Observer/Tomography/PaletteCovariance.mean` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The response of a slot is a function of the label. Its mean is the sum of the response values multiplied by the palette weights.

**Definition 1.2 (One shared label).**

Lean statement: `D5/S3/Observer/Tomography/PaletteCovariance.shared`

*Formalization.* `D5/S3/Observer/Tomography/PaletteCovariance.shared` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

When two slots take the same label, their joint response is the mean of their pointwise product. For independently emitted outcomes the responses can be the two conditional probabilities of the selected outcomes.

**Definition 1.3 (Two independent labels).**

Lean statement: `D5/S3/Observer/Tomography/PaletteCovariance.independent`

*Formalization.* `D5/S3/Observer/Tomography/PaletteCovariance.independent` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The joint response for separately drawn labels is the product of the two single-slot means.

**Definition 1.4 (An observable covariance matrix).**

Lean statement: `D5/S3/Observer/Tomography/PaletteCovariance.contrast`

*Formalization.* `D5/S3/Observer/Tomography/PaletteCovariance.contrast` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Each row indexes a left slot and each column a right slot. The covariance entry is their shared response minus their independent response.

**Theorem 1.5 (The matching contrast vanishes).**

$$\operatorname{sum}\left(w\right) = 1 \Rightarrow \left(\operatorname{det}\left(\operatorname{contrast}\left(w, L, B\right)\right) = 0 \land \left(\left(\forall s \in \mathit{Permutations},\; \operatorname{completeCoefficient}\left(s\right) \ne 0\right) \land \operatorname{alternatingSum}\left(w, L, B\right) = 0\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Tomography/PaletteCovariance.matching_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let I be a finite nonempty index set, used for k labels and for each of the two k-slot lists. Let R be any commutative ring, w a family of weights summing to one, and L,B arbitrary I-by-I response tables with rows indexed by slots. The determinant of the contrast matrix vanishes. Its expansion over permutations σ and subsets S of I also vanishes. The term indexed by σ,S has coefficient sign(σ)(−1)^|S|. For each right slot i outside S it uses the shared response of left slot σ(i) and right slot i; inside S it uses their independent response. Multiply these k factors and sum with the specified coefficients. With S empty the integer coefficient is the nonzero sign of σ.

The contrast matrix factors as L C Bᵀ, where C has entries Cₐᵦ=δₐᵦwₐ−wₐwᵦ. Its row sums vanish because the weights sum to one. Multiplying its zero response on the constant-one vector by the adjugate shows that det(C) annihilates the same vector. Evaluating at a label gives det(C)=0, even in a coefficient ring with zero divisors. Multiplicativity of determinant and expansion of each shared-minus-independent factor give the identity.

For probability weights, every summand corresponds to a preparation with disjoint tied pairs and singleton slots. A complete matching occurs only in its own permutation term with S empty, so its signed contribution survives even after equal preparations are combined. When all slot responses are one, each preparation gives one; the signed sum therefore has total mass zero. Its positive and negative parts normalize to distinct mixtures with identical response to every table of conditional emission probabilities. The three-colour six-slot experiment and its numerical four-colour comparison are documented at https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7296293276.

## References

- Truth anchor: `D5/S3/Observer/Tomography/PaletteCovariance.contrast`
- Truth anchor: `D5/S3/Observer/Tomography/PaletteCovariance.independent`
- Truth anchor: `D5/S3/Observer/Tomography/PaletteCovariance.matching_obstruction`
- Truth anchor: `D5/S3/Observer/Tomography/PaletteCovariance.mean`
- Truth anchor: `D5/S3/Observer/Tomography/PaletteCovariance.shared`
