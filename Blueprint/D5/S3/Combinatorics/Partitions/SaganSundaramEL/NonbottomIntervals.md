# Labels on nonbottom intervals

## Abstract

The native least-label rule transfers above a divisible nonbottom face.

**Theorem 1.1 (Strict labels above bottom).**

Lean statement: `D5/S3/Combinatorics/Partitions/SaganSundaramEL/NonbottomIntervals.registered_strict_el_above_bottom`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/SaganSundaramEL/NonbottomIntervals.registered_strict_el_above_bottom` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Bruce E. Sagan; Sheila Sundaram (2026). *Ordered set partition posets*. DOI: [10.48550/arXiv.2506.23355](https://doi.org/10.48550/arXiv.2506.23355). URL: <https://arxiv.org/pdf/2506.23355v3#page=9>.

*Commentary.*

For d > 0 and n = dm, a closed interval between nonbottom divisible faces has a unique strictly rising ascending cover path, and its label word is strictly lexicographically lower than every competing word.

The full native interval above a retained face already lies in the restriction. The strict label subtracts n−m from the native bad range and preserves the good range. Native merge labels on retained faces are at least n−m. On that range the transformation preserves strict comparisons, including comparisons across the bad and good ranges.

**Theorem 1.2 (Weak labels above bottom).**

Lean statement: `D5/S3/Combinatorics/Partitions/SaganSundaramEL/NonbottomIntervals.registered_weak_el_above_bottom`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Partitions/SaganSundaramEL/NonbottomIntervals.registered_weak_el_above_bottom` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Bruce E. Sagan; Sheila Sundaram (2026). *Ordered set partition posets*. DOI: [10.48550/arXiv.2506.23355](https://doi.org/10.48550/arXiv.2506.23355). URL: <https://arxiv.org/pdf/2506.23355v3#page=9>.

*Commentary.*

On each merge edge the weak label subtracts the source rank m−k, where k is the number of source blocks. Each strict label is at least this rank and the rank rises by one at every merge.

Along two paths of the same interval the rank subtracted at the same position agrees. A strict rise of the original labels is equivalent to a weak rise after subtraction, and strict lexicographic comparison is preserved. For d > 0 and n = dm, the weak label yields a unique weakly rising ascending cover path between ordered nonbottom divisible faces, and its word is strictly lexicographically earlier than the word of every distinct path.

## References

- Truth anchor: `D5/S3/Combinatorics/Partitions/SaganSundaramEL/NonbottomIntervals.registered_strict_el_above_bottom`
- Truth anchor: `D5/S3/Combinatorics/Partitions/SaganSundaramEL/NonbottomIntervals.registered_weak_el_above_bottom`
- Dependency: [D5/S3/Combinatorics/Partitions/SaganSundaramEL/DivisibleCuts](DivisibleCuts.md)
