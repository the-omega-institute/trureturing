# Complete Weight Enumerators and Additive Fourier Transform

## Abstract

The complete weight enumerator and its coefficients can be recovered from the dual code.

**Definition 1.1 (Word composition).**

$$\forall I \in Type,\; \forall A \in Type,\; \forall w \in I \to A,\; \operatorname{composition}\left(w\right) = \sum_{i \in I} (\operatorname{single}\left(\operatorname{eval}\left(w, i\right), 1\right))$$

*Formalization.* `D5/S3/CharacterSums/CompleteWeightEnumerator.wordComposition` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The exponent at each alphabet symbol is its number of occurrences in the word.

**Theorem 1.2 (Symbol multiplicity).**

$$\forall I \in Type,\; \forall A \in Type,\; \forall w \in I \to A,\; \forall a \in A,\; \operatorname{multiplicity}\left(w, a\right) = \operatorname{card}\left(\{i \mid \operatorname{eval}\left(w, i\right) = a\}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/CharacterSums/CompleteWeightEnumerator.wordComposition_apply` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The index type I is finite. The summands of the composition are single-symbol vectors.

**Definition 1.3 (Dot-product dual).**

$$\forall I \in Type,\; \forall A \in Type,\; \forall C \in \operatorname{linearCode}\left(A, I\right),\; \operatorname{dual}\left(C\right) = \operatorname{orthogonal}\left(C, dotProduct\right)$$

*Formalization.* `D5/S3/CharacterSums/CompleteWeightEnumerator.dotProductDual` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Take the orthogonal complement in the word space over the alphabet field, with a finite coordinate set.

**Theorem 1.4 (Membership in the dot-product dual).**

$$\forall I \in Type,\; \forall A \in Type,\; \forall C \in \operatorname{linearCode}\left(A, I\right),\; \forall w \in I \to A,\; w \in \operatorname{dual}\left(C\right) \iff \forall u \in I \to A,\; u \in C \implies \operatorname{dot}\left(u, w\right) = 0$$

*Proof.* Machine-checked in Lean as `D5/S3/CharacterSums/CompleteWeightEnumerator.mem_dotProductDual` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Every word of the original code pairs to zero with a word of the dual.

**Definition 1.5 (Complete weight enumerator).**

$$\forall I \in Type,\; \forall A \in Type,\; \forall K \in Type,\; \forall C \in \operatorname{linearCode}\left(A, I\right),\; \operatorname{enumerator}\left(K, C\right) = \sum_{w \in C} (\operatorname{monomial}\left(\operatorname{composition}\left(w\right), 1\right))$$

*Formalization.* `D5/S3/CharacterSums/CompleteWeightEnumerator.completeWeightEnumerator` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* F. J. MacWilliams and N. J. A. Sloane (1977). *The Theory of Error-Correcting Codes*. URL: <https://archive.org/details/theoryoferrorcor00macw>.

*Commentary.*

For finite coordinates and a finite alphabet field A, add one monomial in the alphabet variables for each codeword. The coefficient field is K.

**Definition 1.6 (Fourier transform over the dual).**

$$\forall I \in Type,\; \forall A \in Type,\; \forall K \in Type,\; \forall C \in \operatorname{linearCode}\left(A, I\right),\; \forall psi \in \operatorname{addChar}\left(A, K\right),\; \operatorname{transform}\left(C, psi\right) = \sum_{u \in \operatorname{dual}\left(C\right)} (\prod_{i \in I} (\sum_{a \in A} (\operatorname{eval}\left(psi, \operatorname{eval}\left(u, i\right) \cdot a\right) \cdot \operatorname{variable}\left(a\right))))$$

*Formalization.* `D5/S3/CharacterSums/CompleteWeightEnumerator.dualWeightEnumeratorTransform` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* F. J. MacWilliams and N. J. A. Sloane (1977). *The Theory of Error-Correcting Codes*. URL: <https://archive.org/details/theoryoferrorcor00macw>.

*Commentary.*

The inner sum is the one-coordinate transform. Take its product over coordinates and sum over all dual words.

**Theorem 1.7 (Complete MacWilliams identity).**

$$\forall I \in Type,\; \forall A \in Type,\; \forall K \in Type,\; \forall C \in \operatorname{linearCode}\left(A, I\right),\; \forall psi \in \operatorname{addChar}\left(A, K\right),\; psi \ne 1 \implies \operatorname{transform}\left(C, psi\right) = \operatorname{card}\left(\operatorname{dual}\left(C\right)\right) \cdot \operatorname{enumerator}\left(K, C\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/CharacterSums/CompleteWeightEnumerator.dualWeightEnumeratorTransform_eq` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* F. J. MacWilliams and N. J. A. Sloane (1977). *The Theory of Error-Correcting Codes*. URL: <https://archive.org/details/theoryoferrorcor00macw>.

*Commentary.*

A and K are fields and the coordinates and alphabet are finite. The inner character sum is the dual size on the code and zero off the code. Expanding the product and using this orthogonality gives the identity.

**Theorem 1.8 (Fourier coefficient counts codewords).**

$$\forall I \in Type,\; \forall A \in Type,\; \forall K \in Type,\; \forall C \in \operatorname{linearCode}\left(A, I\right),\; \forall psi \in \operatorname{addChar}\left(A, K\right),\; \forall d \in \operatorname{compositionSpace}\left(A\right),\; psi \ne 1 \implies \frac{\operatorname{coeff}\left(\operatorname{transform}\left(C, psi\right), d\right)}{\operatorname{card}\left(\operatorname{dual}\left(C\right)\right)} = \operatorname{card}\left(\{w \mid (w \in C) \land (\operatorname{composition}\left(w\right) = d)\}\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/CharacterSums/CompleteWeightEnumerator.coeff_dualWeightEnumeratorTransform_div_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* F. J. MacWilliams and N. J. A. Sloane (1977). *The Theory of Error-Correcting Codes*. URL: <https://archive.org/details/theoryoferrorcor00macw>.

*Commentary.*

When K has characteristic zero, the dual cardinality is invertible in K. The normalized coefficient is the cardinality of the fiber of the composition map.

## References

- Truth anchor: `D5/S3/CharacterSums/CompleteWeightEnumerator.coeff_dualWeightEnumeratorTransform_div_card`
- Truth anchor: `D5/S3/CharacterSums/CompleteWeightEnumerator.completeWeightEnumerator`
- Truth anchor: `D5/S3/CharacterSums/CompleteWeightEnumerator.dotProductDual`
- Truth anchor: `D5/S3/CharacterSums/CompleteWeightEnumerator.dualWeightEnumeratorTransform`
- Truth anchor: `D5/S3/CharacterSums/CompleteWeightEnumerator.dualWeightEnumeratorTransform_eq`
- Truth anchor: `D5/S3/CharacterSums/CompleteWeightEnumerator.mem_dotProductDual`
- Truth anchor: `D5/S3/CharacterSums/CompleteWeightEnumerator.wordComposition`
- Truth anchor: `D5/S3/CharacterSums/CompleteWeightEnumerator.wordComposition_apply`
