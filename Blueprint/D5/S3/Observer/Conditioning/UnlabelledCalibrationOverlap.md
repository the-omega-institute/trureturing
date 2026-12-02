# Recovering globally matched catalogue ranks

## Abstract

Can the whole set of matched catalogue ranks be recovered from local unordered subset signatures?

Two finite rank sets I and J are observed through their own injective scalar calibrations f and g. Denote the number of common calibrated values by h, and let L and R be the sets of source ranks responsible for those common values on the two sides. Fix a positive integer k. Write H for the following identification condition: whenever k ranks of I and k ranks of J have the same set of calibrated values, their two rank sets are equal.

**Theorem 1.1 (Local subset recognition controls all matched labels).**

$$(k > 0 \land H) \implies ((k \le h \implies L = R) \land h \le max(k-1,card(intersection(I,J))))$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Conditioning/UnlabelledCalibrationOverlap.recognized_overlap` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each common output has one source rank in each record. Thus the calibrated image of L under f is the calibrated image of R under g, and both rank sets have cardinality h. If h≥k, pick any i in L and extend its singleton to k matched source ranks A. Pull the observed set f(A) back through the second calibration within J to form B. Each selected value already occurs on the second side, so g(B)=f(A). Injectivity gives |B|=k. The recognition hypothesis yields A=B, placing i in R. Interchanging the two records gives the other inclusion.

When h≥k this common matched rank set lies inside I∩J. When h<k its size is at most k−1. These alternatives yield the stated bound. A set can be recovered even if a calibration permutes its members. For instance, on four common ranks an order reversal can preserve the full unordered set while exchanging rank positions within it.

For the six-height projective clock, k=4. A no-pole projective calibration on the sampled interval preserves or reverses its order. The experiment compares cross-ratios of the sorted quadruples to check the required identification condition on its finite catalogue. Aligning three points and using the identity calibration on all previously shared ranks are separate attainment witnesses for that application. The general theorem starts from injectivity and subset recognition. https://github.com/the-omega-institute/trureturing-books/issues/6171#issuecomment-7358085363

## References

- Truth anchor: `D5/S3/Observer/Conditioning/UnlabelledCalibrationOverlap.recognized_overlap`
