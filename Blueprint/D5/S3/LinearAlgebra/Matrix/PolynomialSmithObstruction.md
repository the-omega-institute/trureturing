# Specialization ranks and polynomial Smith form

## Abstract

A sufficiently early change in specialization rank excludes an ordered Smith diagonal.

**Definition 1.1 (Polynomial Smith form).**

$$\forall R \in Type,\; [CommRing\left(R\right)] \forall n \in \mathbb{N},\; \forall M \in Matrix\left(Fin\left(n\right), Fin\left(n\right), R\right),\; (HasSmithNormalForm\left(M\right)) \Leftrightarrow (\exists U \in Matrix\left(Fin\left(n\right), Fin\left(n\right), R\right),\; \exists V \in Matrix\left(Fin\left(n\right), Fin\left(n\right), R\right),\; \exists d \in Function\left(Fin\left(n\right), R\right),\; (IsUnit\left(det\left(U\right)\right)) \land ((IsUnit\left(det\left(V\right)\right)) \land ((U \cdot M \cdot V = diagonal\left(d\right)) \land (\forall i \in Fin\left(n\right),\; \forall j \in Fin\left(n\right),\; (le\left(i, j\right)) \Rightarrow (Dvd\left(d\left(i\right), d\left(j\right)\right))))))$$

*Formalization.* `D5/S3/LinearAlgebra/Matrix/PolynomialSmithObstruction.HasSmithNormalForm` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The diagonal is reached by row and column changes with unit determinants. Its entries are ordered by divisibility.

**Theorem 1.2 (Specialization rank obstruction).**

$$\forall R \in Type,\; \forall K \in Type,\; [CommRing\left(R\right)] [IsDomain\left(R\right)] [Field\left(K\right)] \forall n \in \mathbb{N},\; \forall M \in Matrix\left(Fin\left(n\right), Fin\left(n\right), Polynomial\left(R\right)\right),\; \forall rho \in RingHom\left(R, K\right),\; \forall a \in K,\; \forall b \in K,\; (det\left(M\right) \ne 0) \Rightarrow ((rank\left(specialize\left(M, rho, a\right)\right) < n - deg\left(det\left(M\right)\right)) \Rightarrow ((rank\left(specialize\left(M, rho, a\right)\right) < rank\left(specialize\left(M, rho, b\right)\right)) \Rightarrow (\neg (HasSmithNormalForm\left(M\right)))))$$

*Proof.* Machine-checked in Lean as `D5/S3/LinearAlgebra/Matrix/PolynomialSmithObstruction.not_hasSmithNormalForm_of_evalTwo_rank_drop` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The specialization map applies the same coefficient homomorphism and evaluates at a or b. If a Smith diagonal exists, the index given by the lower rank is the first factor that vanishes at a but survives at b. This factor has positive degree and divides every later factor. Their number exceeds the determinant degree, which is the sum of all factor degrees.

## References

- Truth anchor: `D5/S3/LinearAlgebra/Matrix/PolynomialSmithObstruction.HasSmithNormalForm`
- Truth anchor: `D5/S3/LinearAlgebra/Matrix/PolynomialSmithObstruction.not_hasSmithNormalForm_of_evalTwo_rank_drop`
