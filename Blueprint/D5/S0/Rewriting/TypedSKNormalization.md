# Full normalization of annotated SK terms

## Abstract

Leftmost outermost reduction normalizes every simply typed SK term.

At an application the search tries the root first. If neither root rule applies, it searches the function and then the argument. The search continues inside arguments of variables and partially applied constants.

**Theorem 1.1 (The selected successor is a contextual step).**

Lean statement: `D5/S0/Rewriting/TypedSKNormalization.step_sound`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKNormalization.step_sound` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For any two annotated terms, if the search returns the second on input of the first, the original reduction relation connects them in one step. The function selects at most one successor even when both sides can reduce.

**Theorem 1.2 (Failure of the search means full normality).**

Lean statement: `D5/S0/Rewriting/TypedSKNormalization.step_none_iff`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKNormalization.step_none_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The search returns no successor exactly when no contextual step is possible. At an application this excludes a root contraction and every step in either subtree.

**Theorem 1.3 (Preservation of the original type).**

Lean statement: `D5/S0/Rewriting/TypedSKNormalization.step_preserves`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKNormalization.step_preserves` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

In any finite context, a selected step from a term with a given type yields a term of that same type. The original checker agrees with declarative typing, and the selected step satisfies the checker preservation theorem.

**Theorem 1.4 (A finite path to a normal form).**

Lean statement: `D5/S0/Rewriting/TypedSKNormalization.terminates`

*Proof.* Machine-checked in Lean as `D5/S0/Rewriting/TypedSKNormalization.terminates` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

For every simply typed term in any finite context, some finite number of selected steps reaches a term of the original type with no further step. The iteration counts exact steps, so a term already in normal form takes zero steps. No bound on the length is assumed.

At atomic types reducibility means accessibility under all contextual steps. At an arrow type it means that application to every reducible argument is reducible at the result type. A variable is reducible at every type in this test on raw terms. Testing an arrow on a variable thus gives accessibility of the function by restriction to steps on the left.

Variables and saturated K and S terms can take further arguments without creating a new contraction at the root. For these heads, reducibility of all immediate successors suffices. Induction on the accessibility of the arguments handles steps within them. The K contraction returns its first argument. The S contraction uses the same reducible argument twice, once with each function. Induction on typing then gives accessibility for every well-typed term, including open terms.

## References

- Truth anchor: `D5/S0/Rewriting/TypedSKNormalization.step_none_iff`
- Truth anchor: `D5/S0/Rewriting/TypedSKNormalization.step_preserves`
- Truth anchor: `D5/S0/Rewriting/TypedSKNormalization.step_sound`
- Truth anchor: `D5/S0/Rewriting/TypedSKNormalization.terminates`
- Dependency: [D5/S0/Rewriting/TypedSK](TypedSK.md)
