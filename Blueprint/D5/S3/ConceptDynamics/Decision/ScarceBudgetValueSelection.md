# Scarce Budgets and Value Selection

## Abstract

Maximal bundles are indicator optima; finite panels miss one iff targets escape.

**Definition 1.1 (Total value of a bundle).**

$$\forall T \in Type, v \in T \to \mathbb{N}, S \in \operatorname{Finset}\left(T\right),\; \operatorname{totalValue}\left(v, S\right) = \sum_{t \in S} v\left(t\right)$$

*Formalization.* `D5/S3/ConceptDynamics/Decision/ScarceBudgetValueSelection.totalValue` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A valuation assigns a natural number to each target, and a finite bundle is valued by the sum over its targets.

**Definition 1.2 (Unique best feasible bundle).**

$$\forall T \in Type, P \in \operatorname{Finset}\left(T\right) \to Prop, v \in T \to \mathbb{N}, S \in \operatorname{Finset}\left(T\right),\; \operatorname{UniqueBest}\left(P, v, S\right) \Leftrightarrow \left(P\left(S\right) \land \left(\forall R \in \operatorname{Finset}\left(T\right),\; P\left(R\right) \Rightarrow \left(R \ne S \Rightarrow \operatorname{totalValue}\left(v, R\right) < \operatorname{totalValue}\left(v, S\right)\right)\right)\right)$$

*Formalization.* `D5/S3/ConceptDynamics/Decision/ScarceBudgetValueSelection.UniqueBest` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The feasibility predicate is arbitrary. A unique best bundle is feasible and strictly beats every other feasible bundle, so no tie is allowed.

**Definition 1.3 (Affordable bundle).**

$$\forall T \in Type, c \in T \to \mathbb{N}, B \in \mathbb{N}, S \in \operatorname{Finset}\left(T\right),\; \operatorname{Affordable}\left(c, B, S\right) \Leftrightarrow \sum_{t \in S} c\left(t\right) \le B$$

*Formalization.* `D5/S3/ConceptDynamics/Decision/ScarceBudgetValueSelection.Affordable` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

Costs and the budget are natural numbers. A target of cost zero is called free; a target whose own cost is within the budget is affordable on its own.

**Definition 1.4 (Indicator valuation of a bundle).**

$$\forall T \in Type, S \in \operatorname{Finset}\left(T\right), t \in T,\; \operatorname{indicatorValue}\left(S\right)\left(t\right) = \operatorname{if}\left(t \in S, 1, 0\right)$$

*Formalization.* `D5/S3/ConceptDynamics/Decision/ScarceBudgetValueSelection.indicatorValue` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

The indicator valuation gives one unit to each target of the bundle and nothing to any other target. Membership is decided classically.

**Theorem 1.5 (Valuation selection under a budget).**

$$\forall T \in Type, c \in T \to \mathbb{N}, B \in \mathbb{N},\; \left(\forall S \in \operatorname{Finset}\left(T\right),\; \operatorname{Maximal}\left(\operatorname{Affordable}\left(c, B\right), S\right) \Leftrightarrow \operatorname{UniqueBest}\left(\operatorname{Affordable}\left(c, B\right), \operatorname{indicatorValue}\left(S\right), S\right)\right) \land \left(\left(\forall W \in \operatorname{Finset}\left(T \to \mathbb{N}\right),\; \operatorname{Finite}\left(\left\{\exists v \in T \to \mathbb{N},\; v \in W \land \operatorname{UniqueBest}\left(\operatorname{Affordable}\left(c, B\right), v, S\right) \mid S \in \operatorname{Finset}\left(T\right)\right\}\right) \land \operatorname{ncard}\left(\left\{\exists v \in T \to \mathbb{N},\; v \in W \land \operatorname{UniqueBest}\left(\operatorname{Affordable}\left(c, B\right), v, S\right) \mid S \in \operatorname{Finset}\left(T\right)\right\}\right) \le \operatorname{card}\left(W\right)\right) \land \left(\left(\left(\exists L \in \operatorname{Finset}\left(T\right), R \in \operatorname{Finset}\left(T\right),\; L \ne R \land \left(\operatorname{Maximal}\left(\operatorname{Affordable}\left(c, B\right), L\right) \land \operatorname{Maximal}\left(\operatorname{Affordable}\left(c, B\right), R\right)\right)\right) \Leftrightarrow \left(\operatorname{Finite}\left(\left\{c\left(t\right) = 0 \mid t \in T\right\}\right) \land \left(\neg \left(\exists S \in \operatorname{Finset}\left(T\right),\; \operatorname{Affordable}\left(c, B, S\right) \land \left(\forall t \in T,\; c\left(t\right) \le B \Rightarrow t \in S\right)\right)\right)\right)\right) \land \left(\left(\forall W \in \operatorname{Finset}\left(T \to \mathbb{N}\right),\; \exists S \in \operatorname{Finset}\left(T\right),\; \operatorname{UniqueBest}\left(\operatorname{Affordable}\left(c, B\right), \operatorname{indicatorValue}\left(S\right), S\right) \land \left(\forall v \in W,\; \neg \operatorname{UniqueBest}\left(\operatorname{Affordable}\left(c, B\right), v, S\right)\right)\right) \Leftrightarrow \left(\operatorname{Finite}\left(\left\{c\left(t\right) = 0 \mid t \in T\right\}\right) \land \left(\forall L \in \operatorname{Finset}\left(T\right),\; \exists t \in T,\; \left(\neg t \in L\right) \land c\left(t\right) \le B\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Decision/ScarceBudgetValueSelection.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

This is the headline theorem of the module. It holds for every cost function and every budget, with no further hypothesis.

First clause: a bundle is maximal among affordable bundles exactly when its own indicator valuation makes it the unique best affordable bundle.

Second clause: a finite panel of valuations selects only finitely many unique best affordable bundles, and at most as many as the panel has valuations, because one valuation has at most one unique best.

Third clause: two distinct maximal affordable bundles exist exactly when free targets are finite and no single affordable bundle contains every target that is affordable on its own.

Fourth clause: every finite panel of valuations misses some bundle that is the unique best of its own indicator valuation exactly when free targets are finite and every finite list of targets omits some target that is affordable on its own.

For the fourth clause, a finite list containing every target affordable on its own confines all affordable bundles to its subsets, and the panel of indicator valuations of those subsets then misses nothing. In the other direction, the panel selects finitely many bundles by the second clause; a target outside their union extends to a maximal affordable bundle that the panel does not select, and the first clause makes it the unique best of its indicator valuation. With unit costs on the natural numbers and budget one, the right-hand side holds; this instance is compiled in the module.

Related results: `D5/S3/ConceptDynamics/Reversibility/WaitingValueReversibility.waiting_value_from_information_and_option_preservation`, `D5/S3/ConceptDynamics/Governance/FiniteAcyclicJudgingGraphRoot.finite_acyclic_judging_graph_has_root`, `D5/S3/ConceptDynamics/Decision/ArbitraryPredictionOppositeOptima.arbitrary_prediction_opposite_unique_optima` and `D5/S3/Quantum/AURICOmega/OmegaArithmeticHorizon.euclid_prime_escape`.

**Theorem 1.6 (Maximal feasible bundles are exactly unique optima of valuations).**

$$\forall T \in Type, P \in \operatorname{Finset}\left(T\right) \to Prop, S \in \operatorname{Finset}\left(T\right),\; \left(\operatorname{Maximal}\left(P, S\right) \Leftrightarrow \operatorname{UniqueBest}\left(P, \operatorname{indicatorValue}\left(S\right), S\right)\right) \land \left(\operatorname{Maximal}\left(P, S\right) \Leftrightarrow \left(\exists v \in T \to \mathbb{N},\; \operatorname{UniqueBest}\left(P, v, S\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Decision/ScarceBudgetValueSelection.maximal_iff_uniqueBest_indicatorValue` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Maximality is inclusion-maximality among feasible bundles. If a bundle is maximal, its own indicator valuation values any other feasible bundle by the size of its overlap with the bundle, and that overlap is a proper subset; so the indicator valuation already makes the bundle the unique best. Conversely, a feasible proper superset would have at least the same total value under any natural-number valuation, contradicting strict optimality.

Rationalizing a choice by a valuation is a classical theme of revealed-preference theory, and optimizing linear objectives over families of feasible sets is a classical theme of combinatorial optimization; the equivalences here are elementary instances of both.

The values must be nonnegative. With integer values the converse fails: on one target with every bundle feasible, value minus one makes the empty bundle the unique best although it is not maximal. This example has not been compiled.

**Theorem 1.7 (Every affordable bundle extends to a unique best exactly when free targets are finite).**

$$\forall T \in Type, c \in T \to \mathbb{N}, B \in \mathbb{N},\; \operatorname{Finite}\left(\left\{c\left(t\right) = 0 \mid t \in T\right\}\right) \Leftrightarrow \left(\forall S \in \operatorname{Finset}\left(T\right),\; \operatorname{Affordable}\left(c, B, S\right) \Rightarrow \left(\exists v \in T \to \mathbb{N}, M \in \operatorname{Finset}\left(T\right),\; S \subseteq M \land \operatorname{UniqueBest}\left(\operatorname{Affordable}\left(c, B\right), v, M\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Decision/ScarceBudgetValueSelection.free_finite_iff_affordable_extends_to_uniqueBest` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

When the free targets are finite, the size of an affordable bundle is at most the number of free targets plus the budget, since each other target costs at least one. Among the affordable supersets of a given bundle one of largest size therefore exists; it has no proper affordable extension, and the previous theorem turns it into a unique best.

When the free targets are infinite, a free target outside any bundle can be added at no cost, so no affordable bundle is maximal and no valuation has a unique best affordable bundle, not even one extending the empty bundle. The statement has no other hypothesis.

**Theorem 1.8 (A scarce pair forces opposite unique bests).**

$$\forall T \in Type, c \in T \to \mathbb{N}, B \in \mathbb{N}, a \in T, b \in T,\; a \ne b \Rightarrow \left(\left(B < c\left(a\right) + c\left(b\right) \Leftrightarrow \left(\forall S \in \operatorname{Finset}\left(T\right),\; \operatorname{Affordable}\left(c, B, S\right) \Rightarrow \left(\neg \left(a \in S \land b \in S\right)\right)\right)\right) \land \left(\operatorname{Finite}\left(\left\{c\left(t\right) = 0 \mid t \in T\right\}\right) \Rightarrow \left(c\left(a\right) \le B \Rightarrow \left(c\left(b\right) \le B \Rightarrow \left(B < c\left(a\right) + c\left(b\right) \Rightarrow \left(\exists vA \in T \to \mathbb{N}, vB \in T \to \mathbb{N}, SA \in \operatorname{Finset}\left(T\right), SB \in \operatorname{Finset}\left(T\right),\; \operatorname{UniqueBest}\left(\operatorname{Affordable}\left(c, B\right), vA, SA\right) \land \left(\operatorname{UniqueBest}\left(\operatorname{Affordable}\left(c, B\right), vB, SB\right) \land \left(a \in SA \land \left(\left(\neg b \in SA\right) \land \left(b \in SB \land \left(\neg a \in SB\right)\right)\right)\right)\right)\right)\right)\right)\right)\right)\right)$$

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Decision/ScarceBudgetValueSelection.scarce_pair_exclusion_and_opposite_uniqueBest` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For two distinct targets, never sharing an affordable bundle is equivalent to their costs together exceeding the budget. Distinctness is needed: if the two targets coincide and the budget is at least its cost but below twice its cost, the scarcity inequality holds while the singleton bundle is affordable.

In the scarce case, if each target is affordable on its own and free targets are finite, each target extends to a maximal affordable bundle, which then omits the other target and is the unique best of its indicator valuation. Each added hypothesis is needed: a target above the budget lies in no affordable bundle, and with infinitely many free targets no unique best exists.

The opposite unique bests do not imply scarcity. With exactly three targets, of costs one, one and two, and budget three, the two unit-cost targets fit together, yet the bundles pairing each of them with the cost-two target are maximal and are unique bests that keep one and drop the other. This example has not been compiled.

## References

- Truth anchor: `D5/S3/ConceptDynamics/Decision/ArbitraryPredictionOppositeOptima.arbitrary_prediction_opposite_unique_optima`
- Truth anchor: `D5/S3/ConceptDynamics/Decision/ScarceBudgetValueSelection.Affordable`
- Truth anchor: `D5/S3/ConceptDynamics/Decision/ScarceBudgetValueSelection.UniqueBest`
- Truth anchor: `D5/S3/ConceptDynamics/Decision/ScarceBudgetValueSelection.free_finite_iff_affordable_extends_to_uniqueBest`
- Truth anchor: `D5/S3/ConceptDynamics/Decision/ScarceBudgetValueSelection.indicatorValue`
- Truth anchor: `D5/S3/ConceptDynamics/Decision/ScarceBudgetValueSelection.maximal_iff_uniqueBest_indicatorValue`
- Truth anchor: `D5/S3/ConceptDynamics/Decision/ScarceBudgetValueSelection.result`
- Truth anchor: `D5/S3/ConceptDynamics/Decision/ScarceBudgetValueSelection.scarce_pair_exclusion_and_opposite_uniqueBest`
- Truth anchor: `D5/S3/ConceptDynamics/Decision/ScarceBudgetValueSelection.totalValue`
- Truth anchor: `D5/S3/ConceptDynamics/Governance/FiniteAcyclicJudgingGraphRoot.finite_acyclic_judging_graph_has_root`
- Truth anchor: `D5/S3/ConceptDynamics/Reversibility/WaitingValueReversibility.waiting_value_from_information_and_option_preservation`
- Truth anchor: `D5/S3/Quantum/AURICOmega/OmegaArithmeticHorizon.euclid_prime_escape`
