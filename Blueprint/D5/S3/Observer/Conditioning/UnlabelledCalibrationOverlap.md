# Recovering ranks from two separate calibrations

## Abstract

When do coincident readings identify the labels of every matched subset?

Two finite rank sets I,J are observed through independent injective scalar calibrations f,g. Their common calibrated values have cardinality h. Let L and R be the source labels of these values in I and J. Fix a positive integer k. Write H when every k-subset in I and k-subset in J with equal calibrated images have the same source labels. Write D when every i in I and j in J with f(i)=g(j) satisfies i=j.

**Theorem 1.1 (Recognition at, above and below the threshold).**

$$(H \iff (k \le h \implies L = R) \land (k < h \implies D)) \land (H \implies h \le M)$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Conditioning/UnlabelledCalibrationOverlap.recognized_overlap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Here M=max(k−1,|I∩J|). If h<k there are too few common outputs to match any k-subset. If h=k the only possible pair consists of L and R, so equality of these sets characterizes recognition. If h>k recognition recovers each individual partner. For a purported unequal matched pair i,j remove j from L. At least k labels remain, including i. Choose k of these labels containing i. The inverse image of their outputs in J contains j, contradicting equality of the two source sets.

Conversely, when the individual partners agree, take a label in one of two subsets with the same output set. A matching label exists in the other subset and must be identical. This works in both directions. At equality of the counts, equal-size containment in L and R gives the same conclusion. For h≥k the recovered common matched set lies in I∩J; when h<k its size is at most k−1.

For example with k=h=4, four ranks with an identity calibration on one side and reversed order on the other recover the set while permuting its partners. To apply the criterion to a finite six-height projective clock one still needs a certificate for recognition under the allowed calibrations. Assume each real projectivity is nondegenerate and its denominator has no zero anywhere on the sampled interval. Each map is then strictly monotone there. Sorting its image either preserves the source order or reverses all four entries, and the cross-ratio is unchanged under this full reversal. Pairwise distinct sorted quadruple cross-ratios on the given catalogue therefore certify recognition. The general theorem makes this a separate input.

## References

- Truth anchor: `D5/S3/Observer/Conditioning/UnlabelledCalibrationOverlap.recognized_overlap`
