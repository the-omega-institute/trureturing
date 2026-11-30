# Ordered differences of two disjoint affine flats

## Abstract

Two disjoint affine flats have five classes of ordered difference weights.

For any natural n, the ambient space V is Fin n → ZMod 3 and has N = 3ⁿ points. The weight of a shift a is the number of ordered pairs (x, y) from B with y − x = a. Summing those weights over the distinct shifts in A counts the ordered triples (a, x, y) with a + x = y. In particular, when A contains zero, every diagonal pair from B contributes.

**Definition 1.1 (Affine flat as a finite set).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats.twoFlatCoset`

*Formalization.* `D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats.twoFlatCoset` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson, Ananthakrishnan Ravi (2026). *The additive triple spectrum in 𝔽₃ⁿ*. URL: <https://arxiv.org/html/2611.37848v1#S7.Thmtheorem6>.

*Commentary.*

For an offset b in V and a linear subspace U, the finite set of points is the translate b + U.

**Theorem 1.2 (Membership by subtraction).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats.mem_twoFlatCoset`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats.mem_twoFlatCoset` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson, Ananthakrishnan Ravi (2026). *The additive triple spectrum in 𝔽₃ⁿ*. URL: <https://arxiv.org/html/2611.37848v1#S7.Thmtheorem6>.

*Commentary.*

For every b, x and U, the point x lies in the translated flat exactly when x − b belongs to U.

**Theorem 1.3 (Disjointness for arbitrary offsets).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats.twoFlatCoset_disjoint_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats.twoFlatCoset_disjoint_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson, Ananthakrishnan Ravi (2026). *The additive triple spectrum in 𝔽₃ⁿ*. URL: <https://arxiv.org/html/2611.37848v1#S7.Thmtheorem6>.

*Commentary.*

For offsets d and e and directions U and W, the flats d + U and e + W are disjoint exactly when e − d lies outside the direction sum U + W.

**Definition 1.4 (Normalized union).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats.twoFlatUnion`

*Formalization.* `D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats.twoFlatUnion` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson, Ananthakrishnan Ravi (2026). *The additive triple spectrum in 𝔽₃ⁿ*. URL: <https://arxiv.org/html/2611.37848v1#S7.Thmtheorem6>.

*Commentary.*

The finite set is the union of U based at zero and the translate b + W. The disjointness hypotheses in the counting results require b to lie outside U + W.

**Theorem 1.5 (Normalization preserves each shift weight).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats.twoFlat_differenceWeight_normalize`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats.twoFlat_differenceWeight_normalize` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson, Ananthakrishnan Ravi (2026). *The additive triple spectrum in 𝔽₃ⁿ*. URL: <https://arxiv.org/html/2611.37848v1#S7.Thmtheorem6>.

*Commentary.*

For disjoint flats d + U and e + W and every shift a, the weight at a equals the weight at the same a in the normalized union with b = e − d. Translation subtracts d from both entries of each ordered pair. The shift set A can therefore be held fixed.

**Theorem 1.6 (The two cross orientations have disjoint cosets).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats.twoFlat_cross_cosets_disjoint`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats.twoFlat_cross_cosets_disjoint` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson, Ananthakrishnan Ravi (2026). *The additive triple spectrum in 𝔽₃ⁿ*. URL: <https://arxiv.org/html/2611.37848v1#S7.Thmtheorem6>.

*Commentary.*

Put S = U + W. For b outside S, the cosets b + S and −b + S are disjoint. In characteristic three their offset difference −2b is b, which is outside S. Each coset is also disjoint from S.

**Theorem 1.7 (Four contributions to the ordered difference weight).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats.twoFlat_differenceWeight`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats.twoFlat_differenceWeight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson, Ananthakrishnan Ravi (2026). *The additive triple spectrum in 𝔽₃ⁿ*. URL: <https://arxiv.org/html/2611.37848v1#S7.Thmtheorem6>.

*Commentary.*

For b outside S, at each shift the self contributions are |U| on U and |W| on W. The contribution from pairs directed from U to b + W is |U ∩ W| on b + S. The reverse contribution is |U ∩ W| on −b + S. Each contribution is zero outside its stated set, and the four contributions add.

**Definition 1.8 (Five classes of shifts).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats.twoFlatClass`

*Formalization.* `D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats.twoFlatClass` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson, Ananthakrishnan Ravi (2026). *The additive triple spectrum in 𝔽₃ⁿ*. URL: <https://arxiv.org/html/2611.37848v1#S7.Thmtheorem6>.

*Commentary.*

The class function sends each index in Fin 5 to the finite set in the corresponding row below. The last row is the complement of the union of the first four rows in V.

**Definition 1.9 (Weight by class index).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats.twoFlatClassWeight`

*Formalization.* `D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats.twoFlatClassWeight` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson, Ananthakrishnan Ravi (2026). *The additive triple spectrum in 𝔽₃ⁿ*. URL: <https://arxiv.org/html/2611.37848v1#S7.Thmtheorem6>.

*Commentary.*

The weight function sends each index in Fin 5 to a natural number. Rows retain their indices when their weights agree or their shift sets are empty.

**Theorem 1.10 (Actual weights on the five rows).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats.twoFlatClass_differenceWeight`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats.twoFlatClass_differenceWeight` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson, Ananthakrishnan Ravi (2026). *The additive triple spectrum in 𝔽₃ⁿ*. URL: <https://arxiv.org/html/2611.37848v1#S7.Thmtheorem6>.

*Commentary.*

For b outside S, every member of each row has that row’s weight in the normalized union.

**Theorem 1.11 (Cardinality of the direction sum).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats.twoFlat_sum_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats.twoFlat_sum_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson, Ananthakrishnan Ravi (2026). *The additive triple spectrum in 𝔽₃ⁿ*. URL: <https://arxiv.org/html/2611.37848v1#S7.Thmtheorem6>.

*Commentary.*

Write I = U ∩ W, p = |U|, q = |W|, c = |I| and h = |S|. For every pair of directions, h = pq/c by the dimension identity for the sum and intersection. The intersection contains zero, so the natural-number division is exact.

**Theorem 1.12 (Cardinalities of the five rows).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats.twoFlatClass_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats.twoFlatClass_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson, Ananthakrishnan Ravi (2026). *The additive triple spectrum in 𝔽₃ⁿ*. URL: <https://arxiv.org/html/2611.37848v1#S7.Thmtheorem6>.

*Commentary.*

For b outside S, the table gives the actual set and weight at each Fin 5 index and the corresponding cardinality. The last capacity counts every shift outside the positive support.

$$
\begin{aligned}\text{Index}&\quad \text{Shifts}&\quad \text{Weight}&\quad \text{Capacity}\\0&\quad I&\quad p+q&\quad c\\1&\quad U\setminus W&\quad p&\quad p-c\\2&\quad W\setminus U&\quad q&\quad q-c\\3&\quad (b+S)\cup(-b+S)&\quad c&\quad 2h\\4&\quad V\setminus(U\cup W\cup(b+S)\cup(-b+S))&\quad 0&\quad N-(p+q-c+2h)\end{aligned}
$$

**Theorem 1.13 (Exact positive support size).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats.twoFlat_differenceSupport_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats.twoFlat_differenceSupport_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson, Ananthakrishnan Ravi (2026). *The additive triple spectrum in 𝔽₃ⁿ*. URL: <https://arxiv.org/html/2611.37848v1#S7.Thmtheorem6>.

*Commentary.*

Under the same separation condition, the number of shifts with positive weight is p + q − c + 2h. The zero-weight row has the remaining N − (p + q − c + 2h) shifts.

**Theorem 1.14 (Size of the disjoint union).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats.twoFlatUnion_card`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats.twoFlatUnion_card` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson, Ananthakrishnan Ravi (2026). *The additive triple spectrum in 𝔽₃ⁿ*. URL: <https://arxiv.org/html/2611.37848v1#S7.Thmtheorem6>.

*Commentary.*

For b outside S, the normalized union has p + q points.

**Theorem 1.15 (Spectrum for a fixed union).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats.twoFlat_tripleCount_iff`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats.twoFlat_tripleCount_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson, Ananthakrishnan Ravi (2026). *The additive triple spectrum in 𝔽₃ⁿ*. URL: <https://arxiv.org/html/2611.37848v1#S7.Thmtheorem6>.

*Commentary.*

For b outside S and any natural numbers s and r, a finite set of s shifts gives exactly r ordered triples if and only if there is a function from Fin 5 to the natural numbers whose values are bounded by the row capacities, sum to s and give weighted sum r. The row counts select distinct shifts, including shifts in the zero-weight row.

**Theorem 1.16 (The spectrum on 27 points).**

Lean statement: `D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats.atMostTwoAffineFlats_example_spectrum`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats.atMostTwoAffineFlats_example_spectrum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Laura Johnson, Ananthakrishnan Ravi (2026). *The additive triple spectrum in 𝔽₃ⁿ*. URL: <https://arxiv.org/html/2611.37848v1#S7.Thmtheorem6>.

*Commentary.*

For every natural r, an ordered triple count of r is attainable with |A| = 2 and |B| = 6 in V = (ZMod 3)³, with B one affine flat or a disjoint union of two affine flats of arbitrary offsets, exactly when r belongs to the finite set below.

A single flat is impossible because its size is a power of three. The two-flat case forces both directions to have size three. For coordinate vectors e₁, e₂, e₃, choose U generated by e₁ and b = e₃. The parallel case takes W = U. Its five capacities in row order are (3, 0, 0, 6, 18), and the weights are (6, 3, 3, 3, 0). Its two-shift totals are $\left\{0, 3, 6, 9, 12\right\}$.

The distinct-direction case takes W generated by e₂. The intersection has size one, so the five capacities are (1, 2, 2, 18, 4), and the weights are (6, 3, 3, 1, 0). Its two-shift totals are $\left\{0, 1, 2, 3, 4, 6, 7, 9\right\}$.

$$
\left\{0, 1, 2, 3, 4, 6, 7, 9, 12\right\}
$$

The two intersection sizes exhaust the possible line pairs. Both coordinate choices satisfy the required offset separation. The finite calculation in the proof enumerates the class selections of total size two, and normalization applies the result to arbitrary disjoint offsets. This is the case n = 3, s = 2, t = 6 and k = 2 of Johnson and Ravi’s Problem 7.6.

## References

- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats.atMostTwoAffineFlats_example_spectrum`
- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats.mem_twoFlatCoset`
- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats.twoFlatClass`
- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats.twoFlatClassWeight`
- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats.twoFlatClass_card`
- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats.twoFlatClass_differenceWeight`
- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats.twoFlatCoset`
- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats.twoFlatCoset_disjoint_iff`
- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats.twoFlatUnion`
- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats.twoFlatUnion_card`
- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats.twoFlat_cross_cosets_disjoint`
- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats.twoFlat_differenceSupport_card`
- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats.twoFlat_differenceWeight`
- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats.twoFlat_differenceWeight_normalize`
- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats.twoFlat_sum_card`
- Truth anchor: `D5/S3/Combinatorics/AdditiveTripleSpectrum/TwoFlats.twoFlat_tripleCount_iff`
- Dependency: [D5/S3/Combinatorics/AdditiveTripleSpectrum/DifferenceWeights](DifferenceWeights.md)
