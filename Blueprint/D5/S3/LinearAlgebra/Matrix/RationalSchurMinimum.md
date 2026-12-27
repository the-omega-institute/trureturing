# Schur completion and minimum for a diagonal rational block

## Abstract

Completed squares for diagonal rational blocks; attained minimum for positive pivots.

All numbers are exact finite ratios, compared by value. A quadratic form has finitely many eliminated coordinates yₖ, and there may be none. The eliminated block is diagonal: the coordinate yₖ has the pivot cₖ, and no product of two different eliminated coordinates occurs.

The mathematics belongs to OmegaMath, and the theorems below apply its proofs.

**Theorem 1.1 (Completed squares with one retained variable).**

$${(\forall a, x, b, c, y, {(\forall k, c_{k} \ne 0)} \Rightarrow a \cdot x^{2} + \sum_{k} {(2 \cdot b_{k} \cdot x \cdot y_{k} + c_{k} \cdot \left(y_{k}\right)^{2})} = {(a - \sum_{k} \frac{\left(b_{k}\right)^{2}}{c_{k}})} \cdot x^{2} + \sum_{k} c_{k} \cdot {(y_{k} + \frac{b_{k}}{c_{k}} \cdot x)}^{2})}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/RationalSchurMinimum.diagonal_schur_completion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The number bₖ couples yₖ to the retained variable x. The pivots may have either sign.

This is Omega.LagrangeSchur.diagonal_schur_complete.

**Theorem 1.2 (Completed squares with a retained vector).**

$${(\forall a, n, x, M, c, y, beta, \left({(\forall k, c_{k} \ne 0)} \land {(\forall k, \operatorname{beta}\left(k\right) = \sum_{i < n} \operatorname{M}\left(k, i\right) \cdot x_{i})}\right) \Rightarrow a + \sum_{k} {(2 \cdot \operatorname{beta}\left(k\right) \cdot y_{k} + c_{k} \cdot \left(y_{k}\right)^{2})} = {(a - \sum_{k} \frac{\operatorname{beta}\left(k\right)^{2}}{c_{k}})} + \sum_{k} c_{k} \cdot {(y_{k} + \frac{\operatorname{beta}\left(k\right)}{c_{k}})}^{2})}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/RationalSchurMinimum.vector_schur_completion` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The retained vector x has n coordinates, numbered from 0. The number beta(k) is the dot product of x with the k-th row of the coupling matrix M. The number a stands for the value of the retained quadratic form at x, and the theorem holds for every rational a. The pivots may have either sign.

This is Omega.LagrangeSchur.vector_schur_complete.

**Theorem 1.3 (The minimum with one retained variable).**

$${(\forall a, x, b, c, {(\forall k, 0 < c_{k})} \Rightarrow \left({(\forall y, {(a - \sum_{k} \frac{\left(b_{k}\right)^{2}}{c_{k}})} \cdot x^{2} \le a \cdot x^{2} + \sum_{k} {(2 \cdot b_{k} \cdot x \cdot y_{k} + c_{k} \cdot \left(y_{k}\right)^{2})})} \land a \cdot x^{2} + \sum_{k} {(2 \cdot b_{k} \cdot x \cdot {(-\left(\frac{b_{k}}{c_{k}} \cdot x\right))} + c_{k} \cdot {(-\left(\frac{b_{k}}{c_{k}} \cdot x\right))}^{2})} = {(a - \sum_{k} \frac{\left(b_{k}\right)^{2}}{c_{k}})} \cdot x^{2}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/RationalSchurMinimum.diagonal_schur_minimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The number bₖ couples yₖ to the retained variable x. The residual is a lower bound for every choice of the eliminated coordinates, and the simultaneous shifts attain it.

This is Omega.LagrangeSchur.diagonal_schur_min.

**Theorem 1.4 (The minimum with a retained vector).**

$${(\forall a, n, x, M, c, beta, \left({(\forall k, 0 < c_{k})} \land {(\forall k, \operatorname{beta}\left(k\right) = \sum_{i < n} \operatorname{M}\left(k, i\right) \cdot x_{i})}\right) \Rightarrow \left({(\forall y, a - \sum_{k} \frac{\operatorname{beta}\left(k\right)^{2}}{c_{k}} \le a + \sum_{k} {(2 \cdot \operatorname{beta}\left(k\right) \cdot y_{k} + c_{k} \cdot \left(y_{k}\right)^{2})})} \land a + \sum_{k} {(2 \cdot \operatorname{beta}\left(k\right) \cdot {(-\frac{\operatorname{beta}\left(k\right)}{c_{k}})} + c_{k} \cdot {(-\frac{\operatorname{beta}\left(k\right)}{c_{k}})}^{2})} = a - \sum_{k} \frac{\operatorname{beta}\left(k\right)^{2}}{c_{k}}\right))}$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/RationalSchurMinimum.vector_schur_minimum` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The retained vector x has n coordinates, numbered from 0. The number beta(k) is the dot product of x with the k-th row of the coupling matrix M. The number a stands for the value of the retained quadratic form at x, and the theorem holds for every rational a.

This is Omega.LagrangeSchur.vector_schur_min.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/RationalSchurMinimum.diagonal_schur_completion`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/RationalSchurMinimum.diagonal_schur_minimum`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/RationalSchurMinimum.vector_schur_completion`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/RationalSchurMinimum.vector_schur_minimum`
