# Weighted paths in the rank grid

## Abstract

Path counts and minors of the monotone rank grid.

A path moves upward in a column or crosses one column to the right at an eligible height. A rightward step has the weight of its departure index, and an upward step has weight one. The path sum satisfies the first-departure recurrence when the sink column is strictly later. At a coincident source and sink the empty path contributes one.

Consider paths starting at height zero in their source columns and ending at the top of their sink columns. If the landing height weakly increases with departure height, strictly ordered source columns and oppositely ordered sink columns force a shared vertex. The signed weighted Lindström–Gessel–Viennot theorem gives nonnegative minors by retaining only the identity matching among disjoint families.

## References

- Dependency: [D5/S3/Combinatorics/Poset/UMEL/Shellability](Shellability.md)
- Dependency: [D5/S3/Combinatorics/WeightedLGV/Signed](../../WeightedLGV/Signed.md)
