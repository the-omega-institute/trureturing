# Splitting the clipped charge of a path arm

## Abstract

Splitting the clipped charge of a path arm.

**Definition 1.1 (Charge along a path arm).**

$$\forall ( n \alpha \beta : \mathbb {Q} ) , \forall ( a : \mathbb {N} ) , \forall ( H : \mathbb {Q} ) , \operatorname{armSum} ( n , \alpha , \beta , a , H ) = \sum_{{j < a}} ( \operatorname{min} ( H + g ( n , a ) - g ( n , j ) , \alpha ) - \operatorname{max} ( 0 , \operatorname{upperTerm} ( n , \beta , a , H , j ) ) )$$

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/ArmSplit.armSum` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Sum the lower-capped heights after subtracting their positive excess above the upper threshold.

**Theorem 1.2 (Height at the tip of an arm).**

$$\forall ( \varepsilon : \mathbb {Q} ) , \forall ( m s : \mathbb {N} ) , s \leq m \implies g ( 2 \cdot m + \varepsilon , m ) - g ( 2 \cdot m + \varepsilon , s ) = q ( \varepsilon , m - s )$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/ArmSplit.tip_feasibility` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The difference of integrated increments at the full half length and the given cut size is the centered quadratic at the complementary index.

**Theorem 1.3 (Nonnegative charge at zero attachment height).**

$$\forall ( \varepsilon \kappa : \mathbb {Q} ) , \forall ( r M a : \mathbb {N} ) , 0 \leq \varepsilon \leq 1 \land 0 \leq \kappa \leq 1 \land a \leq r + M \land ( r \cdot ( r + \kappa ) ) \leq ( M \cdot ( M + \varepsilon - \kappa ) ) \implies 0 \leq \operatorname{armSum} ( ( 2 \cdot ( r + M ) + \varepsilon ) , ( r \cdot ( r + \kappa ) ) , ( M \cdot ( M + \varepsilon - \kappa ) ) , a , 0 )$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/ArmSplit.arm_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

A feasible arm attached at height zero has nonnegative total charge.

**Theorem 1.4 (Clipped arm charge under splitting).**

$$\forall ( \varepsilon \kappa H : \mathbb {Q} ) , \forall ( r M a b : \mathbb {N} ) , 0 \leq \varepsilon \leq 1 \land 0 \leq \kappa \leq 1 \land 1 \leq a \land 1 \leq b \land a + b \leq r + M \land ( r \cdot ( r + \kappa ) ) \leq ( M \cdot ( M + \varepsilon - \kappa ) ) \land 0 \leq H \leq g ( ( 2 \cdot ( r + M ) + \varepsilon ) , r + M ) - g ( ( 2 \cdot ( r + M ) + \varepsilon ) , a + b ) \implies \operatorname{min} ( 0 , \operatorname{armSum} ( ( 2 \cdot ( r + M ) + \varepsilon ) , ( r \cdot ( r + \kappa ) ) , ( M \cdot ( M + \varepsilon - \kappa ) ) , a + b , H ) ) \leq \operatorname{min} ( 0 , \operatorname{armSum} ( ( 2 \cdot ( r + M ) + \varepsilon ) , ( r \cdot ( r + \kappa ) ) , ( M \cdot ( M + \varepsilon - \kappa ) ) , a , H ) ) + \operatorname{min} ( 0 , \operatorname{armSum} ( ( 2 \cdot ( r + M ) + \varepsilon ) , ( r \cdot ( r + \kappa ) ) , ( M \cdot ( M + \varepsilon - \kappa ) ) , b , H ) )$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/ArmSplit.arm_split` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At a common feasible attachment height, the charge clipped above at zero for the combined arm is at most the sum of the two clipped charges.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/ArmSplit.armSum`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/ArmSplit.arm_nonneg`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/ArmSplit.arm_split`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/ArmSplit.tip_feasibility`
- Dependency: [D5/S3/Combinatorics/Graph/Distances/FiniteCutoffs](FiniteCutoffs.md)
