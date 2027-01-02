# Adaptive search on a product of grids

## Abstract

When does a two-stage search recover every point within both budgets?

On axis i there are N(i) blocks of M(i) positions. A point consists of a block x and a position y in it, indexed from zero. Its index on axis i is x(i) times M(i) plus y(i). A threshold test gives one bit. The egg survives exactly when every index reaches its threshold. Each test costs one drop.

In compose(T,f), multiply every coarse threshold on axis i by M(i). At a leaf with label a and b breaks, translate the thresholds and guesses of f(b,a) by a(i) times M(i) on that axis. In Research #525, with N = (6,6,1,1,1) and M = (1,1,6,6,6), the first tree searches two coordinates. It can reserve a different search of the final three coordinates for each break count.

**Theorem 1.1 (What must each leaf leave for the second search?).**

$$\forall d \in \mathbb{N},\; \forall N \in \operatorname{Fin}\left(d\right) \to \mathbb{N},\; \forall M \in \operatorname{Fin}\left(d\right) \to \mathbb{N},\; \forall T \in \operatorname{SmallTree}\left(N\right),\; \forall f \in \mathbb{N} \to \left(\operatorname{Point}\left(N\right) \to \operatorname{SmallTree}\left(M\right)\right),\; \forall e \in \mathbb{N},\; \forall h \in \mathbb{N},\; \left(\operatorname{eggBound}\left(\operatorname{compose}\left(T, f\right)\right) \le e \land \operatorname{depth}\left(\operatorname{compose}\left(T, f\right)\right) \le h\right) \Leftrightarrow \left(\forall b \in \mathbb{N},\; \forall t \in \mathbb{N},\; \forall y \in \operatorname{Point}\left(N\right),\; \operatorname{Terminal}\left(T, b, t, y\right) \Rightarrow \left(b + \operatorname{eggBound}\left(\operatorname{f}\left(b, y\right)\right) \le e \land t + \operatorname{depth}\left(\operatorname{f}\left(b, y\right)\right) \le h\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Budget/EggRefinement.compose_bounds_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The functions eggBound and depth take the largest numbers of breaks and drops over structural paths. Terminal(T,b,t,a) includes every path to a leaf labeled a with b breaks and t drops, even if no input can follow it. Translation changes neither maximum. Add each path's costs to those of its continuation. Every such sum fits exactly when both maxima for the combined tree fit.

**Theorem 1.2 (Can the second search correct a wrong block?).**

$$\forall d \in \mathbb{N},\; \forall N \in \operatorname{Fin}\left(d\right) \to \mathbb{N},\; \forall M \in \operatorname{Fin}\left(d\right) \to \mathbb{N},\; \forall T \in \operatorname{SmallTree}\left(N\right),\; \forall f \in \mathbb{N} \to \left(\operatorname{Point}\left(N\right) \to \operatorname{SmallTree}\left(M\right)\right),\; \forall e \in \mathbb{N},\; \forall h \in \mathbb{N},\; \forall p \in \operatorname{eggBound}\left(\operatorname{compose}\left(T, f\right)\right) \le e,\; \forall q \in \operatorname{depth}\left(\operatorname{compose}\left(T, f\right)\right) \le h,\; \operatorname{Correct}\left(\operatorname{compile}\left(\operatorname{compose}\left(T, f\right), e, h, p, q\right)\right) \Leftrightarrow \left(\forall x \in \operatorname{Point}\left(N\right),\; \forall y \in \operatorname{Point}\left(M\right),\; \operatorname{eval}\left(T, x\right) = x \land \operatorname{eval}\left(\operatorname{f}\left(\operatorname{breakCount}\left(T, x\right), x\right), y\right) = y\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Budget/EggRefinement.correct_compose_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The proofs p and q certify the two budgets. The compiled strategy is correct when it recovers every point. Scaled tests follow T on x, so the actual number of breaks is breakCount(T,x). Every translated guess lies in the selected block. Unique quotient and remainder therefore force the block to be x. Inside that block, each translated comparison has the same outcome as the residual comparison on y. Recovering both digits is also sufficient since every point has such a decomposition.

## References

- Truth anchor: `D5/S3/Observer/Budget/EggRefinement.compose_bounds_iff`
- Truth anchor: `D5/S3/Observer/Budget/EggRefinement.correct_compose_iff`
- Dependency: [D5/S3/Observer/Budget/EggTree](EggTree.md)
