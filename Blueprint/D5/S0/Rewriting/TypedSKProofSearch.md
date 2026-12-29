# Proof search for atoms and implications

## Abstract

Finite subformula saturation decides implicational derivability.

The input is an ordered list of assumptions and one goal. The finite formula list contains all their distinct subformulas. A state is a subset of that list and a formula in it, where the goal belongs to the formula list and can lie outside the subset. For n distinct subformulas there are n times two to the n states. Hypothesis, implication introduction, and implication elimination mark states. Introduction adds the antecedent to the subset and tests the consequent. An antecedent already in the subset leaves the subset unchanged.

**Theorem 1.1 (Finite search succeeds exactly for derivable formulas).**

$$\forall (\Gamma : List Ty) (A : Ty), \operatorname{search}(\Gamma, A) = true \iff \operatorname{Derives}(\Gamma, A)$$

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKProofSearch.search_iff_derives` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Start with all states pending and no marks. In each round, record the first applicable rule for each pending state using only earlier marks. A round that adds a mark removes at least one pending state. The bound by the number of states therefore suffices for closure. The result tests the original goal in the projected context.

Marked states yield Hilbert derivations. Each hypothesis in the root context has an occurrence in the original list. A local context extended for implication introduction also admits the added antecedent as a hypothesis. Modus ponens interprets elimination, and the deduction theorem for K and S interprets introduction. Contexts with the same members admit the same derivations.

For the converse, use the context subsets as worlds, ordered by inclusion. An atom is forced where its state is marked. Marks persist under context extension. For a subformula implication, a mark gives forcing by elimination at every extension. An unmarked implication has an extension that includes its antecedent and still leaves its consequent unmarked, by closure under introduction. Thus forcing agrees with marking on the subformula list. Every derivation in TypedSK.Derives preserves forcing, even when intermediate formulas lie outside the subformula list.

## References

- Truth anchor: `D5/S0/Rewriting/TypedSKProofSearch.search_iff_derives`
- Dependency: [D5/S0/Rewriting/TypedSK](TypedSK.md)
