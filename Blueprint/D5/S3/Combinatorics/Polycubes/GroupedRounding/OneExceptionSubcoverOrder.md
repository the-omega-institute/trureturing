# One-exception row orders on a subcover

## Abstract

The one-exception change bound survives increasing row restriction and regrouping.

**Theorem 1.1 (Transport of the one-exception change bound).**

Lean statement: `D5/S3/Combinatorics/Polycubes/GroupedRounding/OneExceptionSubcoverOrder.retained_order_one_exception`

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Polycubes/GroupedRounding/OneExceptionSubcoverOrder.retained_order_one_exception` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Sascha Kurz (2012). *On minimum sum representations for weighted voting games*. DOI: [10.1007/s10479-012-1108-3](https://doi.org/10.1007/s10479-012-1108-3). URL: <https://arxiv.org/abs/1103.1445v2>.

*Commentary.*

Take two finite families of sets of axes, with the second contained in the first. Their nonempty row listings agree along an increasing selection of positions from the first listing. Each occupied membership pattern is the set of family rows containing some axis. Designate one pattern in the first family and assume all other patterns change their membership bit at most twice along the first listing.

Intersect each old pattern with the second family. Restricting the mask of an axis gives exactly that axis's new mask, so the map reaches every new pattern. Several old patterns can have the same image. Any new pattern different from the image of the designated pattern has an ordinary preimage. Its column is an increasing subsequence of that preimage's column, so the two-change bound follows from the single-column restriction theorem.

The designated image keeps exactly the selected bits of the old designated pattern. If those bits are constant, its change count is zero and every new pattern satisfies the bound. If a selected row differs from the first selected row, some axis distinguishes them. Its new mask supplies a varying choice in the constant case. When the designated image varies, it already supplies the choice.

The listings may repeat or omit family rows, and the selection may retain just one row. The inclusion premise concerns the whole second family, including any unlisted rows, because regrouping uses the whole family.

## References

- Truth anchor: `D5/S3/Combinatorics/Polycubes/GroupedRounding/OneExceptionSubcoverOrder.retained_order_one_exception`
- Dependency: [D5/S3/Combinatorics/Polycubes/IntervalRowFiber](../IntervalRowFiber.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/IntervalThresholdObstruction](../IntervalThresholdObstruction.md)
- Dependency: [D5/S3/Combinatorics/Polycubes/MembershipParityFill](../MembershipParityFill.md)
