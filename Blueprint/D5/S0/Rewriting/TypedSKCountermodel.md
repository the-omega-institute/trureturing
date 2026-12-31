# Finite countermodels

## Abstract

A finite rooted Kripke model certifies failure of implicational proof search.

A certificate lists a positive number of numbered worlds, the root, all edges, and the world and atom pairs assigned true. The checker tests the world bounds, root reachability, the partial order and persistence of atoms. At each implication it checks every successor, including the current world when the order is reflexive.

**Theorem 1.1 (An accepted certificate refutes derivability).**

Lean statement: `D5/S0/Rewriting/TypedSKCountermodel.check_sound`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKCountermodel.check_sound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The root must force every original hypothesis and fail to force the goal. Forcing is persistent under the validated order. Induction on Hilbert derivations covers the two combinator schemata and modus ponens, even when intermediate formulas lie outside the input subformula list.

**Theorem 1.2 (The extracted model passes the checker).**

Lean statement: `D5/S0/Rewriting/TypedSKCountermodel.extract_valid`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKCountermodel.extract_valid` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The failure closure uses the distinct input subformulas. It takes precisely the canonical contexts containing the projected hypotheses. Inclusion gives edges, and the atomic marks give the positive valuations. All successors stay in this cone. In the input subformula domain, restricting the worlds preserves forcing. There are at most two to the power of the subformula count many worlds.

**Theorem 1.3 (A model is produced exactly on failure).**

Lean statement: `D5/S0/Rewriting/TypedSKCountermodel.extract_iff_search`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKCountermodel.extract_iff_search` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Failure here is the false result of the complete finite search on the original context and goal. At the root of the generated model the hypotheses are forced and the goal is unforced.

## References

- Truth anchor: `D5/S0/Rewriting/TypedSKCountermodel.check_sound`
- Truth anchor: `D5/S0/Rewriting/TypedSKCountermodel.extract_iff_search`
- Truth anchor: `D5/S0/Rewriting/TypedSKCountermodel.extract_valid`
- Dependency: [D5/S0/Rewriting/TypedSKProofSearch](TypedSKProofSearch.md)
