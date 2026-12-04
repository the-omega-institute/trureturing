# Nonnegative transmission charge at a centroid

## Abstract

Nonnegative transmission charge at a centroid.

**Definition 1.1 (Charge of one centered transmission).**

$$\forall ( \alpha \beta x : \mathbb {Q} ) , \operatorname{capCharge} ( \alpha , \beta , x ) = \operatorname{min} ( x , \alpha ) - \operatorname{max} ( 0 , x - \beta )$$

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/RootedTransmission.capCharge` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Cap the height at the lower threshold and subtract the positive excess above the upper threshold.

**Definition 1.2 (Centering at a reference vertex).**

$$\forall ( V : \operatorname{Type} ) , [ \operatorname{Fintype} ( V ) ] \forall ( G : \operatorname{SimpleGraph} ( V ) ) , \forall ( c v : V ) , \operatorname{centeredHeight} ( G , c , v ) = \operatorname{transmission} ( G , v ) - \operatorname{transmission} ( G , c )$$

*Formalization.* `D5/S3/Combinatorics/Graph/Distances/RootedTransmission.centeredHeight` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Subtract the reference transmission from each vertex transmission.

**Theorem 1.3 (Nonnegative total charge).**

$$\forall ( V : \operatorname{Type} ) , [ \operatorname{Fintype} ( V ) ] \forall ( G : \operatorname{SimpleGraph} ( V ) ) , \forall ( r M : \mathbb {N} ) , \forall ( \varepsilon \kappa : \mathbb {Q} ) , \operatorname{IsTree} ( G ) \land 0 \leq \varepsilon \leq 1 \land 0 \leq \kappa \leq 1 \land \operatorname{card} ( V ) = ( 2 \cdot ( r + M ) + \varepsilon ) \land 0 \leq ( r \cdot ( r + \kappa ) ) \leq ( M \cdot ( M + \varepsilon - \kappa ) ) \implies \exists c : V , 0 \leq \sum_{{x \in V}} \operatorname{capCharge} ( ( r \cdot ( r + \kappa ) ) , ( M \cdot ( M + \varepsilon - \kappa ) ) , \operatorname{centeredHeight} ( G , c , x ) )$$

*Proof.* Machine-checked in Lean as `D5/S3/Combinatorics/Graph/Distances/RootedTransmission.treeCharge_nonneg` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Choose a transmission minimizer. Its outgoing cuts are at most half the tree order. Induction on the cut sizes combines child charges using the split bound. Each arm at the root contributes at least zero.

## References

- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/RootedTransmission.capCharge`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/RootedTransmission.centeredHeight`
- Truth anchor: `D5/S3/Combinatorics/Graph/Distances/RootedTransmission.treeCharge_nonneg`
- Dependency: [D5/S3/Combinatorics/Graph/Distances/ArmSplit](ArmSplit.md)
- Dependency: [D5/S3/Combinatorics/Graph/Distances/TreeTransmission](TreeTransmission.md)
