# Composing threshold searches under two budgets

## Abstract

A first search can spend more eggs on its shorter paths. How can the next search exploit the resources that remain?

A point has d coordinates with N(i) possible values on axis i. Each query compares all coordinates at once and returns one bit. A break spends one egg. Either outcome costs one query. A leaf returns a guess and spends nothing.

For a search tree T, eggBound and depth are the largest numbers of breaks and queries on any path. Terminal(T,b,t,y) records one path to a leaf labeled y with b breaks in t queries. This includes paths that no point can follow. In andThen(T,f) that leaf is replaced by f(b,y). The two maxima may occur on different paths.

**Theorem 1.1 (Adding budget indices preserves the guess).**

$$\forall d \in \mathbb{N},\; \forall N \in \operatorname{Fin}\left(d\right) \to \mathbb{N},\; \forall T \in \operatorname{SmallTree}\left(N\right),\; \forall e \in \mathbb{N},\; \forall h \in \mathbb{N},\; \forall p \in \operatorname{eggBound}\left(T\right) \le e,\; \forall q \in \operatorname{depth}\left(T\right) \le h,\; \forall x \in \operatorname{Point}\left(N\right),\; \operatorname{prediction}\left(\operatorname{compile}\left(T, e, h, p, q\right), x\right) = \operatorname{eval}\left(T, x\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Budget/EggTree.prediction_compile` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The compiler uses proofs p and q that the tree fits e eggs and h queries. At a leaf it returns the guess. At a query both budgets must be positive. Both children have one fewer query, and only the broken child loses an egg. The indexed strategy and the tree take the same branch on x, so induction gives the same guess.

**Theorem 1.2 (Which budgets suffice for the substituted tree?).**

$$\forall d \in \mathbb{N},\; \forall N \in \operatorname{Fin}\left(d\right) \to \mathbb{N},\; \forall T \in \operatorname{SmallTree}\left(N\right),\; \forall f \in \mathbb{N} \to \left(\operatorname{Point}\left(N\right) \to \operatorname{SmallTree}\left(N\right)\right),\; \forall e \in \mathbb{N},\; \forall h \in \mathbb{N},\; \left(\operatorname{eggBound}\left(\operatorname{andThen}\left(T, f\right)\right) \le e \land \operatorname{depth}\left(\operatorname{andThen}\left(T, f\right)\right) \le h\right) \Leftrightarrow \left(\forall b \in \mathbb{N},\; \forall t \in \mathbb{N},\; \forall y \in \operatorname{Point}\left(N\right),\; \operatorname{Terminal}\left(T, b, t, y\right) \Rightarrow \left(b + \operatorname{eggBound}\left(\operatorname{f}\left(b, y\right)\right) \le e \land t + \operatorname{depth}\left(\operatorname{f}\left(b, y\right)\right) \le h\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Budget/EggTree.andThen_bounds_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Fix a path through T. The continuation starts with the costs of that path already incurred. The maximum of each resulting cost is bounded by its maximum over the entire tree. Conversely carry both costs down the tree. On the broken edge the continuation receives one additional break. The two child bounds combine by taking maxima.

**Theorem 1.3 (Which continuation runs?).**

$$\forall d \in \mathbb{N},\; \forall N \in \operatorname{Fin}\left(d\right) \to \mathbb{N},\; \forall T \in \operatorname{SmallTree}\left(N\right),\; \forall f \in \mathbb{N} \to \left(\operatorname{Point}\left(N\right) \to \operatorname{SmallTree}\left(N\right)\right),\; \forall e \in \mathbb{N},\; \forall h \in \mathbb{N},\; \forall p \in \operatorname{eggBound}\left(\operatorname{andThen}\left(T, f\right)\right) \le e,\; \forall q \in \operatorname{depth}\left(\operatorname{andThen}\left(T, f\right)\right) \le h,\; \forall x \in \operatorname{Point}\left(N\right),\; \operatorname{prediction}\left(\operatorname{compile}\left(\operatorname{andThen}\left(T, f\right), e, h, p, q\right), x\right) = \operatorname{eval}\left(\operatorname{f}\left(\operatorname{breakCount}\left(T, x\right), \operatorname{eval}\left(T, x\right)\right), x\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/Observer/Budget/EggTree.prediction_compileAndThen` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Evaluation on x reaches a leaf whose label is eval(T,x) after breakCount(T,x) breaks. Substitution selects the continuation using those two observations. It runs on the same hidden point. The compilation theorem then transfers this prediction to the indexed strategy.

## References

- Truth anchor: `D5/S3/Observer/Budget/EggTree.andThen_bounds_iff`
- Truth anchor: `D5/S3/Observer/Budget/EggTree.prediction_compile`
- Truth anchor: `D5/S3/Observer/Budget/EggTree.prediction_compileAndThen`
- Dependency: [D5/S3/Observer/Budget/CaoChenMillerEggDropRefutation](CaoChenMillerEggDropRefutation.md)
