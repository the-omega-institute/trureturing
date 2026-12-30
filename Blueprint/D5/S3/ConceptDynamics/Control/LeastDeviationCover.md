# Least deviation support in deterministic recovery

## Abstract

With full observation histories, successful finite-horizon recovery has an attained least set of initial states on which a policy departs from default.

**Theorem 1.1 (The last rescuable cover).**

Lean statement: `D5/S3/ConceptDynamics/Control/LeastDeviationCover.least_deviation_cover`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Control/LeastDeviationCover.least_deviation_cover` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

The policy reads complete observation prefixes. An initial state is touched if a nondefault action occurs on its actual run. Recovery means that the transcript determines the target on admissible states. A terminal support is feasible exactly when its target is constant. An earlier support is feasible exactly when some common action makes every observation child feasible.

When every default child is feasible, take their least touched sets and form their union. If a default child is infeasible, any successful policy must use a nondefault action immediately and touch the entire current support. These rules attain a least set by inclusion whenever the initial support is feasible.

The same set is the union of the supports of last rescuable prefixes of target-mixed all-default leaves. Such a prefix still permits success and its next default observation lies on a path that stays infeasible down to the mixed leaf. The cover calculation includes these prefixes throughout the default tree.

**Theorem 1.2 (A compressed selector for the last action).**

Lean statement: `D5/S3/ConceptDynamics/Control/LeastDeviationCover.compressed_last_action`

*Proof.* Machine-checked in Lean as `D5/S3/ConceptDynamics/Control/LeastDeviationCover.compressed_last_action` (`✓ std3`). ∎

*Source.* Repository-derived.

*Commentary.*

At the last step, the action selector depends only on the compression of the full history. The decoder observes the full history and the last response. A successful selector exists exactly when each compression class has a single action that succeeds on every full-history fiber in that class.

When feasible, the least touched set is the union of the full compression classes on which the default fails for at least one full-history fiber. Keeping the default on every other class and choosing any common successful action on each forced class attains the least set.

## References

- Truth anchor: `D5/S3/ConceptDynamics/Control/LeastDeviationCover.compressed_last_action`
- Truth anchor: `D5/S3/ConceptDynamics/Control/LeastDeviationCover.least_deviation_cover`
