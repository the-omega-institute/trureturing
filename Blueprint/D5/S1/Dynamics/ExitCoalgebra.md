# Finality for the exit-or-continue coalgebra

## Abstract

The final exit-or-continue coalgebra has an infinite continuing state. The bijective countdown fails finality.

**Theorem 1.1 (Every exit-or-continue coalgebra has one map to the final carrier).**

Lean statement: `D5/S1/Dynamics/ExitCoalgebra.final_universal`

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/ExitCoalgebra.final_universal` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Each exit label has no successor and continuation has one successor. This describes a polynomial functor naturally equivalent to a sum of the exit alphabet and the input type. The polynomial M-type supplies the unique corecursive map after transport through that equivalence.

**Theorem 1.2 (The final carrier has a unique self-continuing state).**

Lean statement: `D5/S1/Dynamics/ExitCoalgebra.unique_spine`

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/ExitCoalgebra.unique_spine` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Apply finality to the one-state coalgebra whose transition always continues. A coalgebra map from this source is exactly a choice of a state that continues to itself.

**Theorem 1.3 (The final carrier splits into exit labels and continuation states).**

Lean statement: `D5/S1/Dynamics/ExitCoalgebra.out_bijective`

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/ExitCoalgebra.out_bijective` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The M-type destructor is invertible. Transport that bijection from the polynomial presentation to the sum of the exit alphabet and the continuation carrier.

**Theorem 1.4 (Every finite inspection of the spine continues without an exit).**

Lean statement: `D5/S1/Dynamics/ExitCoalgebra.spine_inspect`

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/ExitCoalgebra.spine_inspect` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At each inspection step the spine returns to itself. Induction on the fuel shows that no finite fuel exposes an exit label.

**Theorem 1.5 (A countdown exits within a given inspection budget exactly at its threshold).**

Lean statement: `D5/S1/Dynamics/ExitCoalgebra.countdown_inspect`

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/ExitCoalgebra.countdown_inspect` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The inspection returns the stored exit label precisely when the number of remaining steps is strictly less than the available fuel. Otherwise it exhausts the fuel without exposing a label.

**Theorem 1.6 (The bijective countdown lacks the map from the singleton loop).**

Lean statement: `D5/S1/Dynamics/ExitCoalgebra.countdown_missing_singleton_morphism`

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/ExitCoalgebra.countdown_missing_singleton_morphism` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The countdown exits at zero and reduces a positive counter by one. The structure map is bijective. A map from the singleton loop would give a counter equal to its successor, which is impossible.

## References

- Truth anchor: `D5/S1/Dynamics/ExitCoalgebra.countdown_inspect`
- Truth anchor: `D5/S1/Dynamics/ExitCoalgebra.countdown_missing_singleton_morphism`
- Truth anchor: `D5/S1/Dynamics/ExitCoalgebra.final_universal`
- Truth anchor: `D5/S1/Dynamics/ExitCoalgebra.out_bijective`
- Truth anchor: `D5/S1/Dynamics/ExitCoalgebra.spine_inspect`
- Truth anchor: `D5/S1/Dynamics/ExitCoalgebra.unique_spine`
