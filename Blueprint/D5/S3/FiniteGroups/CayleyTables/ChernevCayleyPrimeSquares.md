# Exact identifying Cayley-table filling sizes at orders 49, 121 and 289

## Abstract

The minimum identifying filling sizes at orders 49, 121 and 289 are three, four and five.

The number a(n) counts specified cells in a smallest realizable filling whose realizing groups are all isomorphic. A single labeling indexes rows, columns and entries. For each upper bound below, read the displayed labels as exponents in the cyclic group. In any realization the last label represents the (p + 1)st power of the element with label 1. Distinct labels force the pth power to differ from the identity. The element's order divides p², so it generates the whole group.

The lower bounds apply `D5/S3/FiniteGroups/CayleyTables/ChernevCayleyPrimeSquareLowerBound.succ_le_a_prime_sq` with the parameters given below.

**Theorem 1.1 (Exact value at order 49).**

$$a\left(49\right) = 3$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/CayleyTables/ChernevCayleyPrimeSquares.a_order49` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Andrey M. Chernev, Nikolay A. Chernev (2026). *On the Smallest Cayley Table Fill That Uniquely Determines a Group*. DOI: [10.48550/arXiv.2611.25532](https://doi.org/10.48550/arXiv.2611.25532). URL: <https://arxiv.org/abs/2611.25532v1>.

*Commentary.*

The products 1·1 = 2, 2·2 = 4 and 4·4 = 8 reach 7 + 1. For the lower bound, take p = 7 and k = 2. The minor and pair bounds are 4 < 7 and 15 < 49.

**Theorem 1.2 (Exact value at order 121).**

$$a\left(121\right) = 4$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/CayleyTables/ChernevCayleyPrimeSquares.a_order121` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Andrey M. Chernev, Nikolay A. Chernev (2026). *On the Smallest Cayley Table Fill That Uniquely Determines a Group*. DOI: [10.48550/arXiv.2611.25532](https://doi.org/10.48550/arXiv.2611.25532). URL: <https://arxiv.org/abs/2611.25532v1>.

*Commentary.*

The products 1·1 = 2, 2·1 = 3, 3·3 = 6 and 6·6 = 12 reach 11 + 1. For the lower bound, take p = 11 and k = 3. The bounds are 8 < 11 and 36 < 121.

**Theorem 1.3 (Exact value at order 289).**

$$a\left(289\right) = 5$$

*Proof.* Machine-checked in Lean as `D5/S3/FiniteGroups/CayleyTables/ChernevCayleyPrimeSquares.a_order289` (`✓ std3`). ∎

*Resolves.* `Problems/chernev-chernev-2026-cayley-prime-squares` (proved) by `D5/S3/FiniteGroups/CayleyTables/ChernevCayleyPrimeSquares.a_order289` and `D5/S3/FiniteGroups/CayleyTables/ChernevCayleyPrimeSquareLowerBound.succ_le_a_prime_sq` and `D5/S3/FiniteGroups/CayleyTables/ChernevCayleyPrimeSquares.a_order121` and `D5/S3/FiniteGroups/CayleyTables/ChernevCayleyPrimeSquares.a_order49`.

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"chernev-chernev-2026-cayley-prime-squares","declaration_gid":"D5/S3/FiniteGroups/CayleyTables/ChernevCayleyPrimeSquares.a_order289","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"chernev-chernev-2026-cayley-prime-squares","declaration_gid":"D5/S3/FiniteGroups/CayleyTables/ChernevCayleyPrimeSquareLowerBound.succ_le_a_prime_sq","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"chernev-chernev-2026-cayley-prime-squares","declaration_gid":"D5/S3/FiniteGroups/CayleyTables/ChernevCayleyPrimeSquares.a_order121","resolution_kind":"proved"} -->

<!-- scribe-open-problem-resolution-v1 {"problem_slug":"chernev-chernev-2026-cayley-prime-squares","declaration_gid":"D5/S3/FiniteGroups/CayleyTables/ChernevCayleyPrimeSquares.a_order49","resolution_kind":"proved"} -->

*Source.* Repository-derived.

*Acknowledgement.* Andrey M. Chernev, Nikolay A. Chernev (2026). *On the Smallest Cayley Table Fill That Uniquely Determines a Group*. DOI: [10.48550/arXiv.2611.25532](https://doi.org/10.48550/arXiv.2611.25532). URL: <https://arxiv.org/abs/2611.25532v1>.

*Commentary.*

The products 1·1 = 2, 2·2 = 4, 4·4 = 8, 8·1 = 9 and 9·9 = 18 reach 17 + 1. For the lower bound, take p = 17 and k = 4. The bounds are 16 < 17 and 66 < 289.

## References

- Truth anchor: `D5/S3/FiniteGroups/CayleyTables/ChernevCayleyPrimeSquareLowerBound.succ_le_a_prime_sq`
- Truth anchor: `D5/S3/FiniteGroups/CayleyTables/ChernevCayleyPrimeSquares.a_order121`
- Truth anchor: `D5/S3/FiniteGroups/CayleyTables/ChernevCayleyPrimeSquares.a_order289`
- Truth anchor: `D5/S3/FiniteGroups/CayleyTables/ChernevCayleyPrimeSquares.a_order49`
- Dependency: [D5/S3/FiniteGroups/CayleyTables/ChernevCayleyPrimeSquareLowerBound](ChernevCayleyPrimeSquareLowerBound.md)
