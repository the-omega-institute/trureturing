# Hinge cutoffs along an arm

## Abstract

Hinge cutoffs along an arm.

**Definition 1.1 (Upper hinge before truncation).**

$$\forall ( n \beta a H : \mathbb {Q} ) , \forall ( j : \mathbb {N} ) , \operatorname{upperTerm} ( n , \beta , a , H , j ) = H + g ( n , a ) - g ( n , j ) - \beta$$

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/FiniteCutoffs.upperTerm` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Subtract the upper threshold from the height indexed from the tip.

**Definition 1.2 (Lower hinge before truncation).**

$$\forall ( n \alpha a H : \mathbb {Q} ) , \forall ( j : \mathbb {N} ) , \operatorname{lowerTerm} ( n , \alpha , a , H , j ) = \alpha - ( H + ( j + 1 ) \cdot ( n - 2 \cdot a + j ) )$$

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/FiniteCutoffs.lowerTerm` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Subtract the height indexed from the root end from the lower threshold.

**Definition 1.3 (Negative arm charge).**

$$\forall ( n \alpha \beta : \mathbb {Q} ) , \forall ( a : \mathbb {N} ) , \forall ( H : \mathbb {Q} ) , \operatorname{excess} ( n , \alpha , \beta , a , H ) = \sum_{{j < a}} \operatorname{max} ( 0 , \operatorname{upperTerm} ( n , \beta , a , H , j ) ) + \sum_{{j < a}} \operatorname{max} ( 0 , \operatorname{lowerTerm} ( n , \alpha , a , H , j ) ) - a \cdot \alpha$$

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/FiniteCutoffs.excess` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Sum the positive parts of the two hinge terms and subtract the arm length times the lower threshold.

**Theorem 1.4 (Monotonicity of centered path ranks).**

$$\forall ( \varepsilon : \mathbb {Q} ) , \forall ( i j : \mathbb {N} ) , 0 \leq \varepsilon \land i \leq j \implies q ( \varepsilon , i ) \leq q ( \varepsilon , j )$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/FiniteCutoffs.q_monotone` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The quadratic is nondecreasing on the natural number ranks for every nonnegative parity parameter.

**Theorem 1.5 (Monotonicity of integrated cuts).**

$$\forall ( n : \mathbb {Q} ) , \forall ( m i j : \mathbb {N} ) , 2 \cdot m \leq n \land i \leq j \leq m \implies g ( n , i ) \leq g ( n , j )$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/FiniteCutoffs.g_monotone` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The integrated cut polynomial is nondecreasing on cut sizes up to half the order.

**Theorem 1.6 (Changing the direction of arm indexing).**

$$\forall ( n \beta H : \mathbb {Q} ) , \forall ( a j z : \mathbb {N} ) , j + z + 1 = a \implies \operatorname{upperTerm} ( n , \beta , a , H , j ) = H + ( z + 1 ) \cdot ( n - 2 \cdot a + z ) - \beta$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/FiniteCutoffs.reverse_height` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Complementary indices identify the same vertex height in the two arm orders.

**Theorem 1.7 (An arm attached at height zero).**

$$\forall ( \varepsilon \kappa : \mathbb {Q} ) , \forall ( r M a d : \mathbb {N} ) , 0 \leq \varepsilon \leq 1 \land 0 \leq \kappa \leq 1 \land a + d = r + M \land ( r \cdot ( r + \kappa ) ) \leq ( M \cdot ( M + \varepsilon - \kappa ) ) \implies \operatorname{excess} ( ( 2 \cdot ( r + M ) + \varepsilon ) , ( r \cdot ( r + \kappa ) ) , ( M \cdot ( M + \varepsilon - \kappa ) ) , a , 0 ) \leq 0$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/FiniteCutoffs.root_excess` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Taking cutoffs at the positive parts reduces the excess to the support inequality at height zero.

**Theorem 1.8 (Adjacent arm excesses).**

$$\forall ( \varepsilon \kappa H : \mathbb {Q} ) , \forall ( r M a d : \mathbb {N} ) , 0 \leq \varepsilon \leq 1 \land 0 \leq \kappa \leq 1 \land 1 \leq a \land 1 \leq d \land a + d = r + M \land ( r \cdot ( r + \kappa ) ) \leq ( M \cdot ( M + \varepsilon - \kappa ) ) \land 0 \leq H \leq q ( \varepsilon , d - 1 ) \implies ( a + 1 ) \cdot \operatorname{max} ( 0 , \operatorname{excess} ( ( 2 \cdot ( r + M ) + \varepsilon ) , ( r \cdot ( r + \kappa ) ) , ( M \cdot ( M + \varepsilon - \kappa ) ) , a , H ) ) \leq a \cdot \operatorname{max} ( 0 , \operatorname{excess} ( ( 2 \cdot ( r + M ) + \varepsilon ) , ( r \cdot ( r + \kappa ) ) , ( M \cdot ( M + \varepsilon - \kappa ) ) , a + 1 , H ) )$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/FiniteCutoffs.adjacent_excess` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For a positive arm length and a feasible common attachment height, the positive excess per vertex is nondecreasing when the arm grows by one.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/FiniteCutoffs.adjacent_excess`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/FiniteCutoffs.excess`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/FiniteCutoffs.g_monotone`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/FiniteCutoffs.lowerTerm`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/FiniteCutoffs.q_monotone`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/FiniteCutoffs.reverse_height`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/FiniteCutoffs.root_excess`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/FiniteCutoffs.upperTerm`
- Dependency: [D5/S3/Combinatorics/Graph/Distances/TransmissionArithmetic](TransmissionArithmetic.md)
