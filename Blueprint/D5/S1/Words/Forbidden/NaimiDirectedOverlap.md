# Directed borders and cyclic replacement

## Abstract

Directed borders characterize bijective cyclic replacement at the same positions.

**Theorem 1.1 (A criterion for positional cyclic replacement).**

Lean statement: `D5/S1/Words/Forbidden/NaimiDirectedOverlap.result`

*Proof.* Machine-checked in Lean as `D5/S1/Words/Forbidden/NaimiDirectedOverlap.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Ramin Naimi (2026). *Swapping Compatible Words*. DOI: [10.48550/arXiv.2610.31967](https://doi.org/10.48550/arXiv.2610.31967). URL: <https://arxiv.org/html/2610.31967v2#S8.p1>.

*Commentary.*

Take a finite alphabet and a cycle of at least three distinct patterns of common positive length. An occurrence compares the whole pattern with the window at a fitting zero-based start. The domain contains all finite linear hosts, including the empty word. The replacement is a bijection on each host length. For every start and label, the input has that occurrence exactly when the output has the successor occurrence at the same start.

A directed border length from one pattern to another is a length at which a suffix of the first equals a prefix of the second. The table includes every ordered pair, the diagonal, length zero, and full length. The bijection exists exactly when advancing both labels leaves every directed border set unchanged.

To see necessity, glue two patterns along any common suffix and prefix. The forward map carries the two occurrences to the same starts for the successor patterns. Gluing the successor patterns and applying the inverse proves the reverse inclusion of border sets.

For sufficiency, check each overlap in a partial record. If its letters agree, the coordinates outside the union of its windows can be filled freely. Otherwise the count is zero. The border table preserves these counts under relabeling. Finite inclusion–exclusion enforces absence at all other fitting label–start pairs, giving equal exact fiber sizes.

Order the alphabet and pair the two exact fibers by lexicographic rank. The inverse keeps that rank and rotates labels backward. The rank and record return after one circuit of the labels. This construction enumerates words of the given length and can change letters outside the prescribed windows.

**Definition 1.2 (The lengthwise permutation and its inverse).**

Lean statement: `D5/S1/Words/Forbidden/NaimiDirectedOverlap.cyclicPermutation`

*Formalization.* `D5/S1/Words/Forbidden/NaimiDirectedOverlap.cyclicPermutation` (`✓ std3`).

*Source.* Repository-derived.

*Acknowledgement.* Ramin Naimi (2026). *Swapping Compatible Words*. DOI: [10.48550/arXiv.2610.31967](https://doi.org/10.48550/arXiv.2610.31967). URL: <https://arxiv.org/html/2610.31967v2#S8.p1>.

*Commentary.*

With a finite enumeration, decidable equality, and an alphabet order, the certified map uses the underlying equivalence for each length. Its certificate gives the occurrence biconditional and the cycle-length period.

## References

- Truth anchor: `D5/S1/Words/Forbidden/NaimiDirectedOverlap.cyclicPermutation`
- Truth anchor: `D5/S1/Words/Forbidden/NaimiDirectedOverlap.result`
