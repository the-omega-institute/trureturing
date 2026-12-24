# When an enlarged OR rule follows the original trajectories

## Abstract

Equal-length replacements characterize eventual simulation and bound OR entropy.

**Definition 1.1 (Boolean update).**

Lean statement: `D5/S1/Dynamics/Symbolic/BooleanORSupport.step`

*Formalization.* `D5/S1/Dynamics/Symbolic/BooleanORSupport.step` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A finite support specifies the offsets inspected at each site. The output is true if any inspected site is true. Iteration replaces the support by its repeated sumset.

**Definition 1.2 (Matching length and displacement).**

Lean statement: `D5/S1/Dynamics/Symbolic/BooleanORSupport.Replacements`

*Formalization.* `D5/S1/Dynamics/Symbolic/BooleanORSupport.Replacements` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

For each offset of the larger support, a positive number of copies must have the same sum as equally many original steps. For instance two steps of size one can be exchanged for zero and two.

**Definition 1.3 (Uniform time of agreement).**

Lean statement: `D5/S1/Dynamics/Symbolic/BooleanORSupport.Simulates`

*Formalization.* `D5/S1/Dynamics/Symbolic/BooleanORSupport.Simulates` (`✓ std3`).

*Source.* Repository-derived.

*Commentary.*

A single startup time works for every initial configuration. From that time onward the smaller rule reproduces the whole trajectory when initialized at the reached state.

**Theorem 1.4 (A criterion for nested supports).**

Lean statement: `D5/S1/Dynamics/Symbolic/BooleanORSupport.simulation_iff`

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Symbolic/BooleanORSupport.simulation_iff` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Insert one offset at a time. Once enough steps are taken, either an original step appears or the repeated new step can be replaced. The startup times add. Conversely, probe a single lit site to obtain an equality of sumsets. Repeatedly extract an original step from an offset plus a residual sum. A residual repeats in this finite set. Cancellation along the cycle gives the required replacement.

**Theorem 1.5 (The entropy cost of a finite prefix).**

Lean statement: `D5/S1/Dynamics/Symbolic/BooleanORSupport.entropy_of_tail`

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Symbolic/BooleanORSupport.entropy_of_tail` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

On each finite observation window, encode a trace by its startup block and the trace of the second dynamics from the reached state. The code is injective. For a fixed window the block contributes a constant factor, which disappears in the exponential growth rate. Take the supremum over windows.

**Theorem 1.6 (Enlarging support cannot increase entropy under replacement).**

Lean statement: `D5/S1/Dynamics/Symbolic/BooleanORSupport.result`

*Proof.* Machine-checked in Lean as `D5/S1/Dynamics/Symbolic/BooleanORSupport.result` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

Apply the uniform agreement criterion to the two Boolean rules and then the trace bound. Adding the midpoint to two offsets preserves the comparison because two midpoint steps have the displacement of one step of each original kind.

## References

- Truth anchor: `D5/S1/Dynamics/Symbolic/BooleanORSupport.Replacements`
- Truth anchor: `D5/S1/Dynamics/Symbolic/BooleanORSupport.Simulates`
- Truth anchor: `D5/S1/Dynamics/Symbolic/BooleanORSupport.entropy_of_tail`
- Truth anchor: `D5/S1/Dynamics/Symbolic/BooleanORSupport.result`
- Truth anchor: `D5/S1/Dynamics/Symbolic/BooleanORSupport.simulation_iff`
- Truth anchor: `D5/S1/Dynamics/Symbolic/BooleanORSupport.step`
- Dependency: [D5/S1/Dynamics/Symbolic/MonoidCADichotomyRefutation](MonoidCADichotomyRefutation.md)
