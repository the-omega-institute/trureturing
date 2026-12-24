# Fair pruning on finite sets

## Abstract

Fair pruning reaches the greatest common fixed subset with sharp call bounds.

Quantum Geometry §24.1 treats one repeated deletion rule without assuming monotonicity. The existing Lean theorem bounds both the time to stabilization and the number of strict changes by the initial cardinality. Here call n applies its indexed rule to the state after n calls. Different labels may carry the same rule.

Write S(n) for the state after n calls from A₀, and C for the union of common fixed subsets of A₀. Fairness means every label occurs arbitrarily late. Bounded(B, σ) means that every half-open window of B call indices contains every label.

**Theorem 1.1 (Fair pruning reaches the greatest common fixed subset).**

$$\forall X,R, U: R \to \operatorname{Set}\left(X\right) \to \operatorname{Set}\left(X\right), \Sigma: \mathbb{N} \to R, A_{0}:\operatorname{Set}\left(X\right),\\\operatorname{Finite}\left(X\right) \land (\forall r\in R, \operatorname{Monotone}\left(U_{r}\right) \land \forall A:\operatorname{Set}\left(X\right), U_{r}(A) \subseteq A) \land \operatorname{Fair}\left(\Sigma\right) \Rightarrow\\\operatorname{IsGreatest}\left(\{A \mid A \subseteq A_{0} \land \forall r\in R, U_{r}(A)=A\}, C\right) \land (\exists N\in \mathbb{N}, \forall n \geq N, \operatorname{S}\left(n\right)=C)$$

*Proof.* Machine-checked in Lean as `D5/S1/FixedPoints/FairPruningStabilization.fair_stabilizes_at_core` (`✓ std3`). ∎

*Citation.* Krzysztof R. Apt (1999). *The Essence of Constraint Propagation*. DOI: [10.1016/S0304-3975(99)00032-8](https://doi.org/10.1016/S0304-3975(99)00032-8). URL: <https://ir.cwi.nl/pub/17342/17342A.pdf>.

*Commentary.*

Monotonicity preserves each common fixed subset under every call and makes their union fixed by every rule. The descending states have a constant tail, and fairness makes that tail common fixed. C is nonempty exactly when the initial set contains a nonempty common fixed subset. Because the empty initial set gives the empty core, all initial sets have the same core exactly when there is no nonempty common fixed set. Apt's Section 2.1, Theorem 7 and Corollary 8, give the qualitative stabilization under reverse inclusion.

For m positive, let τ(m, B, d) be d if m is one and B times d if m is at least two. In the upper bound, d counts the initial elements outside C. In the witnesses the initial set is the full ambient set.

**Theorem 1.2 (Exact stabilization time under bounded gaps).**

$$\forall m,B\in \mathbb{N}, 0<m \Rightarrow\\{}((\exists \Sigma: \mathbb{N} \to \operatorname{Fin}\left(m\right), \operatorname{Bounded}\left(B, \Sigma\right)) \Leftrightarrow m \leq B)\\\land (\forall X, U: \operatorname{Fin}\left(m\right) \to \operatorname{Set}\left(X\right) \to \operatorname{Set}\left(X\right), \Sigma: \mathbb{N} \to \operatorname{Fin}\left(m\right), A_{0}:\operatorname{Set}\left(X\right),\\{}\operatorname{Finite}\left(X\right) \land (\forall r\in \operatorname{Fin}\left(m\right), \operatorname{Monotone}\left(U_{r}\right) \land \forall A:\operatorname{Set}\left(X\right), U_{r}(A) \subseteq A) \land \operatorname{Bounded}\left(B, \Sigma\right) \Rightarrow\\{}\forall n \geq \tau(m,B,\lvert A_{0} \setminus C \rvert), \operatorname{S}\left(n\right)=C)\\\land (m \leq B \Rightarrow \forall d \in \mathbb{N}, \exists U: \operatorname{Fin}\left(m\right) \to \operatorname{Set}\left(\operatorname{Fin}\left(d\right)\right) \to \operatorname{Set}\left(\operatorname{Fin}\left(d\right)\right), \Sigma: \mathbb{N} \to \operatorname{Fin}\left(m\right),\\{}(\forall r\in \operatorname{Fin}\left(m\right), \operatorname{Monotone}\left(U_{r}\right) \land \forall A:\operatorname{Set}\left(\operatorname{Fin}\left(d\right)\right), U_{r}(A) \subseteq A) \land \operatorname{Bounded}\left(B, \Sigma\right) \land C=\emptyset \land \lvert \operatorname{Fin}\left(d\right) \setminus C \rvert=d \land\\{}(\forall n\in \mathbb{N}, \operatorname{S}\left(n\right)=C \Leftrightarrow \tau(m,B,d) \leq n))\\\land (2 \leq m \Rightarrow \forall T\in \mathbb{N}, \exists U: \operatorname{Fin}\left(m\right) \to \operatorname{Set}\left(\operatorname{Fin}\left(1\right)\right) \to \operatorname{Set}\left(\operatorname{Fin}\left(1\right)\right), \Sigma: \mathbb{N} \to \operatorname{Fin}\left(m\right),\\{}(\forall r\in \operatorname{Fin}\left(m\right), \operatorname{Monotone}\left(U_{r}\right) \land \forall A:\operatorname{Set}\left(\operatorname{Fin}\left(1\right)\right), U_{r}(A) \subseteq A) \land \operatorname{Fair}\left(\Sigma\right) \land \lvert \operatorname{Fin}\left(1\right) \setminus C \rvert=1 \land \operatorname{S}\left(T\right) \neq C)$$

*Proof.* Machine-checked in Lean as `D5/S1/FixedPoints/FairPruningStabilization.exact_stabilization_time` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The first bounded window must have a distinct call for every label. Conversely, a periodic word of length B containing every label meets each label in every sliding window.

A bounded window beginning before arrival at C strictly decreases the state. Equal endpoints would make every intermediate state constant while all rules act. Count successive disjoint windows from time zero. Each such window before arrival removes at least one of the d elements. With one label, every single call is such a window. If d is zero, the initial state is already C.

On the full set of d ordered elements, one rule keeps an element exactly when it belongs to the state and has a larger companion there. The other labels act by identity. The active rule deletes the largest element from each nonempty state. With multiple labels, place the active rule last in each period of length B. Its calls reach state times B, 2B and so on through B times d. With one label it acts on every call. Taking d equal to one and B greater than the prescribed time gives the fair delay witness.

## References

- Truth anchor: `D5/S1/FixedPoints/FairPruningStabilization.exact_stabilization_time`
- Truth anchor: `D5/S1/FixedPoints/FairPruningStabilization.fair_stabilizes_at_core`
