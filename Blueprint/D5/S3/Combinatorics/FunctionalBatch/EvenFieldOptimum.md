# Optimal Functional Batch Length in the Remaining Even-Field Range

## Abstract

The remaining even-field range of Kılıç–Ravagnani–Salizzoni Problem 3.13

**Definition 1.1 (Functional batch length).**

$$\forall K \in Field,\; \forall s \in Nat,\; \forall t \in Nat,\; \forall n \in Nat,\; \operatorname{admissibleLength}\left(K, s, t, n\right) = \left(\exists G \in \operatorname{Matrix}\left(\operatorname{Fin}\left(s\right), \operatorname{Fin}\left(n\right), K\right),\; \operatorname{rank}\left(G\right) = s \land \operatorname{Serves}\left(K, \operatorname{col}\left(G\right), t\right)\right)$$

*Formalization.* `D5/S3/Combinatorics/FunctionalBatch/EvenFieldOptimum.admissibleLength` (`✓ std3`).

*Citation.* Altan B. Kılıç, Alberto Ravagnani, Flavio Salizzoni (2025). *The Length of Functional Batch and PIR Codes*. URL: <https://arxiv.org/abs/2508.02586v2>.

*Commentary.*

A generator is a matrix with s rows and n columns and rank s. The predicate Serves quantifies over all functions from Fin t to K^s with nonzero values. The predicate Recovers checks pairwise disjointness and span membership at each request index. One matrix serves every ordered list of t nonzero requests in the column space K^s. For each list there are pairwise disjoint finite sets of column indices whose corresponding linear spans contain the requests. Requests and column values can repeat, and the recovery sets may have arbitrary sizes.

**Theorem 1.2 (Two tagged copies of the projective points serve every list).**

$$\forall K \in FiniteField,\; \forall ell \in Nat,\; \forall s \in Nat,\; 2 \le ell \Rightarrow \left(1 \le s \Rightarrow \left(\operatorname{card}\left(K\right) = 2^{ell} \Rightarrow \left(\forall u \in \operatorname{Projectivization}\left(K, \operatorname{Fin}\left(s\right) \to K\right) \to \left(\operatorname{Fin}\left(s\right) \to K\right),\; \left(\forall p \in \operatorname{Projectivization}\left(K, \operatorname{Fin}\left(s\right) \to K\right),\; \operatorname{projectiveOrbit}\left(\operatorname{u}\left(p\right)\right) = \operatorname{some}\left(p\right)\right) \Rightarrow \left(\operatorname{card}\left(\operatorname{Fin}\left(2\right)\times\operatorname{Projectivization}\left(K, \operatorname{Fin}\left(s\right) \to K\right)\right) = 2 \cdot \operatorname{projectiveCount}\left(2^{ell}, s\right) \land \left(\operatorname{span}\left(K, \operatorname{range}\left(\operatorname{doubledColumns}\left(u\right)\right)\right) = Top \land \left(\forall r \in \operatorname{Fin}\left(\operatorname{projectiveCount}\left(2^{ell}, s\right)+1\right) \to \left(\operatorname{Fin}\left(s\right) \to K\right),\; \left(\forall i \in \operatorname{Fin}\left(\operatorname{projectiveCount}\left(2^{ell}, s\right)+1\right),\; \neg \operatorname{r}\left(i\right) = 0\right) \Rightarrow \left(\exists R \in \operatorname{Fin}\left(\operatorname{projectiveCount}\left(2^{ell}, s\right)+1\right) \to \operatorname{Finset}\left(\operatorname{Fin}\left(2\right)\times\operatorname{Projectivization}\left(K, \operatorname{Fin}\left(s\right) \to K\right)\right),\; \left(\forall i \in \operatorname{Fin}\left(\operatorname{projectiveCount}\left(2^{ell}, s\right)+1\right),\; 1 \le \operatorname{card}\left(\operatorname{R}\left(i\right)\right) \land \operatorname{card}\left(\operatorname{R}\left(i\right)\right) \le 2\right) \land \operatorname{Recovers}\left(K, \operatorname{doubledColumns}\left(u\right), r, R\right)\right)\right)\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FunctionalBatch/EvenFieldOptimum.doubled_projective_upper` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Isaac Barouch Essayag, Aryeh Lev Zabokritskiy (2026). *The Functional Batch Conjecture And Its Extension To All Finite Fields*. URL: <https://arxiv.org/abs/2611.34382v1>.

*Commentary.*

Fix any nonzero vector on each projective point. Use it at both tagged indices for the point. The resulting 2N columns span K^s. A nonzero demand coefficient produces a determinant permutation and a direction for each selected entry. A translate witness places the direction in the span of the real row and column endpoints. Each real row index and each real column index occurs at most once. Zero endpoints contribute no index. Matching fibers of the demanded and selected directions assigns recoveries of size one or two to the original request list.

**Theorem 1.3 (Repeated requests force the unrestricted lower bound).**

$$\forall K \in Field,\; \forall V \in \operatorname{VectorSpace}\left(K\right),\; \forall C \in FiniteType,\; [\operatorname{Fintype}\left(\operatorname{Projectivization}\left(K, V\right)\right)] \forall g \in C \to V,\; \forall t \in Nat,\; \operatorname{Serves}\left(K, g, t\right) \Rightarrow \operatorname{card}\left(\operatorname{Projectivization}\left(K, V\right)\right) \cdot 2 \cdot t \le (\operatorname{card}\left(\operatorname{Projectivization}\left(K, V\right)\right)+1) \cdot \operatorname{card}\left(C\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FunctionalBatch/EvenFieldOptimum.length_mul_bound` (`✓ std3`). ∎

*Citation.* Isaac Barouch Essayag, Aryeh Lev Zabokritskiy (2026). *The Functional Batch Conjecture And Its Extension To All Finite Fields*. URL: <https://arxiv.org/abs/2611.34382v1>.

*Commentary.*

The carrier C and the projectivization of V are finite. Put N equal to the projective point count. For t repeats of direction p, every recovery is nonempty. If a are singletons, their disjointness gives 2t − a at most n. Each singleton uses a different nonzero column in direction p. Summing the resulting bounds over projective directions counts each nonzero column once and gives 2tN at most (N + 1)n. At t = N + 1 this forces n to be at least 2N. The argument allows zero columns, repeated column values and all recovery sizes. Compare Essayag and Zabokritskiy, Lemma 2.5.

**Theorem 1.4 (Least length in positive dimensions over even fields).**

$$\forall K \in FiniteField,\; \forall ell \in Nat,\; \forall s \in Nat,\; 2 \le ell \Rightarrow \left(1 \le s \Rightarrow \left(\operatorname{card}\left(K\right) = 2^{ell} \Rightarrow \operatorname{IsLeast}\left(\{n\mid\operatorname{admissibleLength}\left(K, s, \frac{(2^{ell})^{s}-1}{2^{ell}-1}+1, n\right)\}, 2 \cdot \frac{(2^{ell})^{s}-1}{2^{ell}-1}\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/FunctionalBatch/EvenFieldOptimum.projectiveBatch_isLeast_quotient` (`✓ std3`). ∎

*Source.* Repository-derived.

*Acknowledgement.* Altan B. Kılıç, Alberto Ravagnani, Flavio Salizzoni (2025). *The Length of Functional Batch and PIR Codes*. URL: <https://arxiv.org/abs/2508.02586v2>.

*Commentary.*

For every finite field of order q = 2^ℓ with ℓ at least two and dimension s at least one, put N = (q^s − 1)/(q − 1). The quotient is in the natural numbers and divides exactly. The least length at t = N + 1 is 2N in the model of Kılıç, Ravagnani and Salizzoni. The rank condition follows from the span of the fixed doubled columns. The minimum uses the unrestricted service predicate and the lower bound for all column families.

The published binary result is equation (6) in Kılıç, Ravagnani and Salizzoni, attributed to Yohananov and Yaakobi and independently to Hollmann, Khathuria, Riet and Skachek. In dimension one, two singleton columns attain the bound. Their Theorem 3.1 gives the dimension-two equality. Essayag and Zabokritskiy give the odd-order result in Theorem 2.3 and Corollary 1.2(b), and identify the remaining even-field range in Section 5. At q = 4 and s = 3 the formula gives 22 requests and 42 columns.

## References

- Truth anchor: `D5/S3/Combinatorics/FunctionalBatch/EvenFieldOptimum.admissibleLength`
- Truth anchor: `D5/S3/Combinatorics/FunctionalBatch/EvenFieldOptimum.doubled_projective_upper`
- Truth anchor: `D5/S3/Combinatorics/FunctionalBatch/EvenFieldOptimum.length_mul_bound`
- Truth anchor: `D5/S3/Combinatorics/FunctionalBatch/EvenFieldOptimum.projectiveBatch_isLeast_quotient`
- Dependency: [D5/S3/Combinatorics/FunctionalBatch/ProjectiveOrbit](ProjectiveOrbit.md)
