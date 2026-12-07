# Indistinguishable probability mixtures on partial matchings

## Abstract

For each finite nonempty set of k labels, two distinct probability mixtures on the partial matchings of k left slots and k right slots have identical joint readings for every normalized palette on that label set and every pair of slot response tables.

**Definition 1.1 (Encoding the tied pairs and singletons).**

Lean statement: `D5/S3/Observer/Tomography/PaletteCovariance.matchingKey`

*Formalization.* `D5/S3/Observer/Tomography/PaletteCovariance.matchingKey` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Use two labelled lists of k slots. A permutation and a subset specify the experiment. A right slot outside the subset shares one draw with the left slot selected by the permutation. For a right slot inside the subset both endpoints draw independently. The key keeps the partner of each tied right slot and the set of independently prepared left slots.

**Definition 1.2 (The finite preparation space).**

Lean statement: `D5/S3/Observer/Tomography/PaletteCovariance.Preparation`

*Formalization.* `D5/S3/Observer/Tomography/PaletteCovariance.Preparation` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A preparation is a key realized by some permutation and some subset. Different completions of a partial matching give the same preparation whenever their tied pairs and their unmatched slots agree.

**Definition 1.3 (One prepared joint response).**

Lean statement: `D5/S3/Observer/Tomography/PaletteCovariance.response`

*Formalization.* `D5/S3/Observer/Tomography/PaletteCovariance.response` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Multiply one shared-label moment for each tied pair and one single-slot mean for each unmatched left or right slot. These products depend only on the labelled partial matching.

**Definition 1.4 (Probability weights on preparations).**

Lean statement: `D5/S3/Observer/Tomography/PaletteCovariance.IsProbability`

*Formalization.* `D5/S3/Observer/Tomography/PaletteCovariance.IsProbability` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Every preparation has a nonnegative mass, and the sum of these masses is one.

**Definition 1.5 (The observed reading).**

Lean statement: `D5/S3/Observer/Tomography/PaletteCovariance.reading`

*Formalization.* `D5/S3/Observer/Tomography/PaletteCovariance.reading` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Form a mixture by taking the preparation-weighted sum of the individual responses.

**Definition 1.6 (The difference across all calibrations).**

Lean statement: `D5/S3/Observer/Tomography/PaletteCovariance.contrastProfile`

*Formalization.* `D5/S3/Observer/Tomography/PaletteCovariance.contrastProfile` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

At each real palette with total weight one and each pair of response tables, subtract the second mixture reading from the first. The two mixture laws have the same joint response in every experiment exactly when this whole profile is zero.

**Theorem 1.7 (Two distinct preparation laws have the same observable response).**

$$\forall I \in \mathit{FiniteNonemptySets},\; \exists p \in \operatorname{MixturePairs}\left(I\right),\; \operatorname{IsProbability}\left(\operatorname{first}\left(p\right)\right) \land \left(\operatorname{IsProbability}\left(\operatorname{second}\left(p\right)\right) \land \left(\operatorname{first}\left(p\right) \ne \operatorname{second}\left(p\right) \land \operatorname{contrastProfile}\left(p\right) = 0\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Tomography/PaletteCovariance.matching_obstruction` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every finite nonempty label set I, take |I| left slots and |I| right slots. There exist distinct probability distributions on their partial matchings whose joint responses agree for every normalized palette on I and every pair of response tables. The two distributions are chosen before the palette or tables. Taking the responses to be indicator probabilities yields identical observed outcome laws, under independent draws across prepared blocks and conditionally independent emissions given the labels.

For each left-right pair subtract the product of its two means from its shared-label moment. This covariance matrix factors through the palette matrix with entries δₐᵦwₐ−wₐwᵦ, whose row sums vanish. Its all-ones null vector gives determinant zero. Expand the determinant by permutations and expand each product by the subsets of independent slots. The signed sum of preparation responses therefore vanishes for every calibration.

Sum the signed coefficients of all terms representing the same partial matching to get d(t). The complete identity matching has only one completion. Its empty subset and identity permutation give coefficient 1. Giving every slot response one shows that the sum of d over actual preparations is zero. Set Z equal to the sum of |d(t)|. The complete matching makes Z positive. The masses (|d(t)|+d(t))/Z and |d(t)|/Z are nonnegative and sum to one. At the complete identity matching their masses are 2/Z and 1/Z. Their readings differ by the signed response divided by Z, which vanishes for all calibrated tables.

The finite nonempty palette is used for both lists of slot indices and for the colour law. For a single label, the tied and independent preparations already give the same reading. With more than one label individual preparations can differ in their readings, while the two constructed mixture laws still give the same observations. The three-colour six-slot experiment and its four-colour comparison are documented at https://github.com/the-omega-institute/trureturing-books/issues/3967#issuecomment-7296293276.

## References

- Truth anchor: `D5/S3/Observer/Tomography/PaletteCovariance.IsProbability`
- Truth anchor: `D5/S3/Observer/Tomography/PaletteCovariance.Preparation`
- Truth anchor: `D5/S3/Observer/Tomography/PaletteCovariance.contrastProfile`
- Truth anchor: `D5/S3/Observer/Tomography/PaletteCovariance.matchingKey`
- Truth anchor: `D5/S3/Observer/Tomography/PaletteCovariance.matching_obstruction`
- Truth anchor: `D5/S3/Observer/Tomography/PaletteCovariance.reading`
- Truth anchor: `D5/S3/Observer/Tomography/PaletteCovariance.response`
