# Cancelling incomplete matchings with private row signs

## Abstract

How can a sum over partial assignments of rows to columns retain exactly the permutation terms?

**Theorem 1.1 (The signed sum over partial injections equals the permanent).**

$$\sum_{f}w(f) \sum_{b}s(f,b)=\operatorname{per}(A)$$

*Proof.* Machine-checked in Lean as `D5/S3/Geometry/AngularReadouts/RookCancellation.cancellation` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Let A be a square matrix over a commutative ring. A partial injection f chooses at most one entry of each row and each column. Its weight w(f) is the product of the chosen entries. The inner sum runs over Boolean assignments b to the missing rows. The sign s(f,b) is the product of one factor per missing row, equal to −1 for true and 1 for false.

Fix f and expand the independent marker choices. Each missing row supplies a factor 1+(−1)=0. If every row is assigned, the marker assignment is unique and its product is 1. On a finite square board, a full injection is bijective. Inverting that bijection lists the selected entries in column order, exactly as in the permanent. The empty matrix has one empty bijection and contributes 1.

In the three-literal witness construction, a Boolean marker may be selected only on an empty row. Giving each such marker weight −1 realizes this sum and leaves the full matching polynomial.

## References

- Truth anchor: `D5/S3/Geometry/AngularReadouts/RookCancellation.cancellation`
